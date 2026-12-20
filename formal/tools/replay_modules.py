"""Optional module-by-module supplement to a fresh whole-environment replay."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
modules = sorted('.'.join(p.relative_to(root).with_suffix('').parts)
                 for p in (root/'I41').rglob('*.lean'))
if not modules:
    sys.exit('No local modules found')

def replay(name):
    result = subprocess.run(['leanchecker', '--verbose', name], cwd=root,
                            env={**os.environ, 'LEAN_NUM_THREADS': '1'},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return name, result

failed = []
with ThreadPoolExecutor(max_workers=2) as workers:
    for name, result in workers.map(replay, modules):
        if result.returncode or f'replaying {name}' not in result.stdout.splitlines():
            print(f'FAIL {name} (exit {result.returncode})\n{result.stdout}', flush=True)
            failed.append(name)
        else:
            print(f'OK {name}', flush=True)
if failed:
    sys.exit(f'Modules requiring investigation: {failed}')
print(f'All {len(modules)} local modules replayed separately from their imports.')
