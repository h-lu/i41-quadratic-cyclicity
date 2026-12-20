# 命题 3.1 的独立 Lean 证明

[proposition_3_1](I41/Count/Proposition.lean) 已对任意固定闭合畸变界、论文允许的全部 C³ 闭合函数证明完整 W 上的两个计重数界。这里记录证明顺序和定量常数。证明直接使用原始 v、z，在固定横坐标上变分，独立于几何上界与达界构造。

## 已建立的定义

[Interval](I41/Circuit/Interval.lean) 的 W 使用定义 2.1 的真实通行和内外两层固定窗口。[Closure](I41/Count/Closure.lean) 定义 Closing、logSlope、delta 和 Proposition31。AtMost(W,f,n) 对任意有限零点集和正整数权重作全称量化，权重 m 要求 0 至 m−1 阶导数为零。Rolle.step 让权重总和每次至多损失 1。Closing.displacement_count 用 Δ′=1−exp ℒ 将 ℒ 的 2 界推出 Δ 的 3 界。下面说明对任意 C 和所有足够小参数及闭合斜率统一的 2 界。

## 保留 v 和 z 的两侧方程

写 P=Rℓ−SM，Q=M′ℓ−M(ℓ′+S)。P 在 0 附近有唯一单零点 v₀。取 ε=±1，t=ε(v−v₀)，f=ε P/ℓ²，k=ε S/ℓ，A=M/ℓ，D=z+A（这里的 D 等于原来的 D 除以 ℓ）。精确恒等式为

    A′=kA+f(b+l),   z′=kz+f z/D,    D′=kD+f(z/D+b+l)
    b+l=Q/P,        l=ε(−d/t+t c(v)),       d=−Q(v₀)/P′(v₀).

Q/P 在 v₀ 作一次多项式除法后即可得 c，c→3，c′、c″有界。可先取足够小的固定图，再取参数邻域，使 .99t≤f≤1.01t，|k|≤2，|b| 小，2≤c≤4。d>0 时令 L=d/t+t，H=l′/f。两侧有

    |l|≤4L,  L/(2t²) ≤ ε H ≤ 10 L/t²,  |H′|≤100L/t³.

t=0 时使用 f(b+l) 的多项式表达式。a=A(0)，z₀=z(0)，来自两个图的值相同。A 的比较估计直接从 A′ 得出。所有图的定义域为 0≤t≤T，T=δ−εv₀，δ/2≤T≤2δ。

## 直接变分

E=log z₀。先用 J=∂E log z，J(0)=1，J′=−f z J/D²。末端 T 上的输入或输出对 E 的导数为 z J。取 ℳ=log(z J)+log D−(1+b)log z。则

    ℳ′=(1−b)k+f l/D,   ∂E ℳ′=l J′.

两侧 ℳ(0) 相等，末端修正有界。故 log T′（此处 T′ 代表真实的出口高度映射对输入的导数）为有界项加 ∫₋fl/D−∫₊fl/D。ℒ 对 E 的导数为有界系数乘两侧末端 J 加 ∫₊l(−J′)−∫₋l(−J′)。若 d≤0，前一个式子即排除所有足够大的出口导数。即使 d>0，正贡献至多为 2d 乘两侧 ∫1/D 之和。

[Run](I41/Count/Run.lean) 的 Valid 记录从实际通行图推得的微分方程，生成定理为 Deform.valid。[Weights](I41/Count/Weights.lean) 证明两种初值归一化，[Terminal](I41/Count/Terminal.lean) 将末端观测逐项接回真实出口和任意闭合函数。

## 已核验的分支

1. [Loss](I41/Count/Loss.lean) 证明 ρ 为两个窗口上高度及归一化分母的共同下界时，若两侧每点满足 d(m²+t²) ≤ C₁ mD，m>0，则闭合斜率不超过 exp(−7−8C₁+6 log ρ) 即有 ℒ<0。直接比较有理原函数，无须积分。d≤0 取 C₁=0 即可。
2. [Shape](I41/Count/Shape.lean) 由线性微分不等式得到 A 的有向上下界。[Wide](I41/Count/Wide.lean) 取 m²=z₀，mr=D₀。当 0≤d≤m/100，a≤m² 时，D≥(D₀+t²)/1000，包括 D₀ 任意小的情形。若有 ℒ 零点且闭合斜率足够小，则 d/√D₀ 任意大，因而 d/r 大。在 t≤r 证明 z≤2m²，D≤9mr。[Drop](I41/Count/Drop.lean) 证明两侧 1−J(r)≥1/100000；[Root.wide_sign](I41/Count/Root.lean) 给出 ℒ′<0。
3. 若 |a|、z₀≤Ld²（L≥10000），取 N=100L，r=Nd，[Narrow](I41/Count/Narrow.lean) 在正侧 [r/2,r] 证明 A≤0，z≤31r²，故 1−J(r)≥1/300。固定小 x>r，[Outer](I41/Count/Outer.lean) 证明正侧 V(x)≤2V(T)，负侧 (z(x)+E)J(x)≤2(z₀+E)J(0)，其中 E=2|a|+2d+|b|。两侧 εA(x)≥x³/4，因而 J(x) 可任意小，统一得到 ℒ′<0。
4. [Regime](I41/Count/Regime.lean) 的 bounded_pole_count 合并前三项。任意固定 L、C 下，若 d≤0 或 a≤Ld²，取参数及闭合斜率充分小，整个 W 上 ℒ 至多一重，位移 Δ 至多二重。
5. [Scale](I41/Count/Scale.lean) 把余下 d>0，a>Ld² 分支的大导数输入限制到任意小的 z₀/a。写 m²=a，若 z₀≥w m²、0<w≤1，d≤m/100，则 D≥w(m²+t²)/200，适用第 1 项。

## 余下分支的曲率

使用微分算子 ∂I=−q ∂E，q=(a−b z₀/(1−b))/(a+z₀)>0。以下重新归一化 J=−∂I log z，J(0)=q。定义 V=DJ，Z=D−V，F=1−J，K=∂I log|∂I z|，U=K−b+J(1+b−z/D)，B₁=∂I U，J₁=∂I J。直接在固定 t 微分，得到

    J′=−f z J/D²,      (Z/z)′=(f/D)(1−(1−b−l) Z/z)
    V′=(k+f(b+l)/D)V,   U(0)=B₁(0)=0,    U′=l(−J′)
    J₁=J(U+b+J(z/D−b)),     B₁′=l(−J′)(K+2zJ/D).
    g=U−lF,   g′=−l′ F
    Q₁=B₁+l J₁−H V F
    Q₁′=−(H′+kH)VF+l′Jg.

这些式子省去对反函数和移动末端额外求导的步骤。尤其 Z/z 在 0 的初值恰为 1/(1−b)。

[Layer](I41/Count/Layer.lean) 取 α=10⁻²⁰，M=10³⁰，m=√a，起始点 t_c=20m，η≤δ/2。先按畸变界和窗口选 η 使 (8+1/ρ+|C|)η≤10⁻³²δ²，再取 L=η⁻² 使 d≤ηm；使 |b|≤η，m≤η/M，εA(η)≥η³/4。[Fraction](I41/Count/Fraction.lean) 证明 Z/z 在 [0,η] 与 1 相差至多 100η。在 [0,Mm] 有 D≥a/2，故可用第 5 项和指数比较保证 z≤α a/2。由正侧 V(η)≤2V(T) 很小与负侧 V(η)>0，结合 V=A+z(1−Z/z)，可推出两侧 z(η)≥αη²。对整个跨度取最小输入推下界，最大输入推中心高度上界。令 p 为 z=αt² 在 [t_c,η] 的首次命中，则 p≥Mm。

在 t≤t_c 用 z≤2z_c、D≥a/2、J≤1 直接估计 U、B₁、F。t_c≤t≤p 上 D/t²≤1/100，[Initial](I41/Count/Initial.lean) 和 [Propagation](I41/Count/Propagation.lean) 证明

    |g|≤10⁸ L z/t²,    |Q₁|≤10¹⁴ L V z/t⁴.

右边对数导数分别为 L′/L−2/t+k+f/D 和 L′/L−4/t+2k+(f+fb+j)/D，均不小于 t/(2D)。Q₁′ 的恒等式直接使用 g 的界。在 p 处 |A|/p²≤10⁻⁵⁸，V/p²≤10⁻⁵⁷，J≤10⁻³⁵。由 B₁=H V F+Q₁−l J₁ 得 [Sign](I41/Count/Sign.lean) 的 ε B₁≥10⁻²¹ J(p)L(p)。

在 t≥p，[Tail](I41/Count/Tail.lean) 给出 αt²/2≤z≤.6t²，−tJ′≥1.5 J，且 T J(T)≤p J(p)。直接用 −(4d/p+12t)J 的导数作上界得到 |U−U(p)|≤12L(p)J(p)，并控制 B₁ 的余量。整个末段有 ε B₁≥10⁻²²J(p)L(p)。[End](I41/Count/End.lean) 把闭合函数及 K−U−b 所致二阶误差控制在 10⁻²³J(p)L(p) 以内。[Phase](I41/Count/Phase.lean) 在真实 W 上接回两臂，整段得到 ∂I² ℒ<0。用 [Orientation](I41/Count/Orientation.lean) 对 ℒ 和 ∂I ℒ 连用两次计重数 Rolle 排除三个计重数零点。

[Proposition](I41/Count/Proposition.lean) 选择并合并所需的邻域和闭合斜率常数，在固定 C、固定截面下给出统一结论。显式窗口版本为 `reference_count`。[Orders](I41/Count/Orders.lean) 中的 `proposition_3_1_orders` 同时给出光滑性、位移导数公式以及整个零点集上的重数和。逐项公理查询见 [Verify](Verify.lean)。

## 与真实首返的衔接

[有限段、捕获与归约](FINITE-PLAN.md) 将命题 3.1 应用于原十二系数场，并证明实际首返的统一计重数界。[共同截面](I41/Reduction/Shared.lean) 明确给出每个场的一张截面和同一个返回区间。上述分析均以 v4 为准，未涉及四环共存附录。

## 两个上界在同一实际场上取等

[Saturation](I41/Count/Saturation.lean) 证明，按本文的重数约定，出现与界相同数量的不同零点就能推出这些零点全都简单。将三个返回位移零点排序后，Rolle 定理在两个开间隙中各给出至少一个 ℒ 零点。因此恰好有两个，且均简单。[Realization](I41/Realization.lean) 和 [Result](I41/Result.lean) 将这一点接到同一实际场的三条双曲周期轨。它们在公共截面上的三个输入恰好穷尽整个 W 上的位移零点。

## 首个非零导数和全部零点

令 ord(f,x) 为所有非零导数阶数的下确界，包含 0 阶。若没有非零导数，其值为扩展自然数的无穷大。[Orders](I41/Count/Orders.lean) 证明 `Jets f x m` 当且仅当 m ≤ ord(f,x)。用每个根的权重一先得到有限性，再排除无限重，最后以真实的阶数作权重。因此 `AtMost S f n` 与“全部零点有限且其阶数和 ≤ n”互推。取 n 为 2 或 3 时，`AtMost.first_nonzero` 给出的阶数均在函数已有的光滑性范围内。

[ReturnOrders](I41/ReturnOrders.lean) 对实际位移使用 Δ(h+t) = −(P(t)−t)，这里 P 是平移到 h 的高度返回函数。首个非零导数的阶数与原截面上的首返重数相等。`actual_order_sum` 在原场邻域内将计数写成真实几何图像的有限和，`Realization.order_totals` 证明达界实例中两个和同时取等。[Hausdorff](I41/Hausdorff.lean) 的 `Compatible.common_section` 把同一截面的结论传至每个事先选定的相容度量。
