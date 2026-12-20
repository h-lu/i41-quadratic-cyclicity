"""Check the pinned proof source and allowed foundational axioms offline."""
from hashlib import sha256
from pathlib import Path
import json, re, subprocess, sys, tempfile
root=Path(__file__).resolve().parent.parent
def require(test, msg):
    if not test:
        sys.exit(msg)
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
def read_manifest(path):
    return {path: sha for sha,path in (line.split('  ',1) for line in (root/path).read_text().splitlines())}
def check_pins():
    require((root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0','Wrong Lean pin')
    require(digest(root/'lake-manifest.json')=='9d69a118ea2a36ef24194d8c0e8bd124bafe0e1b39f3e8435933cb437e4fd3d8','Unexpected dependency lockfile')
    check_lean([root/'tools'/name for name in ('Inventory.lean','Contract.lean','ProofPaths.lean')])
    packages=json.loads((root/'lake-manifest.json').read_text())['packages']
    require(any(p['name']=='mathlib' and p['rev']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842' for p in packages),'Wrong Mathlib pin')
def check_checkouts():
    check_pins()
    packages=json.loads((root/'lake-manifest.json').read_text())['packages']
    for p in packages:
        repo=root/'.lake'/'packages'/p['name']
        require((repo/'.git').exists(),f"Missing Git checkout for {p['name']}")
        git=['git','-C',str(repo)]
        rev=subprocess.check_output(git+['rev-parse','HEAD'],text=True).strip()
        require(rev==p['rev'],f"Wrong checkout for {p['name']}")
        changed=subprocess.check_output(git+['status','--porcelain'],text=True)
        require(not changed,f"Local changes in {p['name']}")
        print('Checkout',p['name'],rev)
    print(f'All {len(packages)} locked package checkouts matched and were clean.')
def check_sources():
    check_pins()
    require(digest(root/'vendor/LICENSE')=='5bc74cbb31600d059b159b93eeac5ebe05c8eee36073c55fb291a825693255df','Missing upstream license')
    refs=read_manifest('evidence/upstream.sha256')
    actual={str(p.relative_to(root)) for p in (root/'vendor').rglob('*.lean')}
    require(set(refs)==actual and len(refs)==946,'Unexpected upstream source set')
    require(not any(f'vendor/FourCycles/{name}.lean' in refs for name in ['Main','Attainment','FourLower','Conclusion','Statement']),'Unexpected target dependency')
    with tempfile.TemporaryDirectory(dir=root/'.lake') as tmp:
        for p in actual:
            if digest(root/p)!=refs[p]:
                out=Path(tmp)/p
                out.parent.mkdir(exist_ok=True,parents=True)
                out.write_bytes((root/p).read_bytes())
        subprocess.run(['patch','--silent','--fuzz=0','--batch','-R','-p1','-i',str(root/'evidence/lean436.patch')],cwd=tmp,check=True)
        for p in actual:
            orig=Path(tmp)/p
            require(digest(orig if orig.exists() else root/p)==refs[p],f'Upstream source mismatch in {p}')
    source=[*root.glob('*.lean'),*(root/'I41').rglob('*.lean'),*(root/'vendor').rglob('*.lean')]
    check_lean(source)
    print(f'Checked {len(source)} Lean files, including {len(refs)} audited dependency sources.')

def check_lean(source):
    bad=re.compile(r'\b(?:sorry|admit|sorryAx|native_decide|axiom|opaque|unsafe|implemented_by|run_cmd|run_tac)\b')
    for p in source:
        data=p.read_text()
        require(not bad.search(data),f'Forbidden declaration, tactic or placeholder in {p}')
        require('I41Theorem11' not in data and 'import Challenge' not in data, f'Forbidden import in {p}')
def check_local():
    check_pins()
    require(not (root/'vendor').exists(),'The local proof must not have a vendor tree')
    require('FourCycles' not in (root/'lakefile.toml').read_text(),'Unexpected external Lean library')
    sources = [*root.glob('*.lean'), *(root/'I41').rglob('*.lean'), *(root/'tools').glob('*.lean')]
    check_lean(sources)
    refs = read_manifest('evidence/local.sha256')
    require({str(p.relative_to(root)):digest(p) for p in sources} == refs,
            'Local Lean source set or contents changed')
    print(f'Checked {len(sources)} local Lean files including the verification tools.')
def check_axioms(path):
    names=re.findall(r'^#print axioms (\S+)',(root/'Verify.lean').read_text(),re.M)
    r=re.compile(r"(?m)^'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$")
    report=r.findall(Path(path).read_text())
    require(len(names)>0 and [n for n,_ in report]==names,'Incomplete auditor output')
    for n,a in report:
        require(not a or set(re.split(r',\s*',a))<={'propext','Quot.sound','Classical.choice'},f'Unexpected axioms for {n}: {a}')
    print(f'All {len(names)} transitive axiom checks passed.')
if __name__=='__main__':
    if sys.argv[1:] == ['--local']:
        check_local()
    elif sys.argv[1:] == ['--checkouts']:
        check_checkouts()
    elif len(sys.argv)==1:
        (root/'.lake').mkdir(exist_ok=True)
        check_sources()
    else:
        check_axioms(sys.argv[1])
