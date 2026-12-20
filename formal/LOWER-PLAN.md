# 实际三环达界的证明路线

入口为 [I41.sharp](I41/Sharp.lean)。所有下述步骤均为已编译的 Lean 证明。达界使用显式扰动和散度积分，通用闭合映射的计重数问题单独处理。

## 同一个极限模型

取 e=h²，m=2h⁵，κ=h⁴/2−1.01h⁵。令 P(ξ)=(1+ξ)(e−ξ)(1.5e−ξ)，u=entry(e,r) 为由积分等式确定的正配对点。[Action](I41/Lower/Action.lean) 构造原函数并给出配对唯一性。[Three](I41/Lower/Three.lean) 的 `three_simple_model` 证明对同一个足够小的 h>0，位移 κ−u²/2+mr²/2 在 [0.1,0.125]、[0.978,0.98]、[0.9985,0.999] 内各有简单根。窗口端点异号，在每个闭窗口内缩放导数的绝对值至少 1/100。

## 二次场与选参顺序

[Coordinates](I41/Lower/Coordinates.lean) 使用 X=√3 x/2，Y=√3 x/4+3 y/4 和正时间缩放。原基场化为 H₁，其中 Hc=(X−Y+X²,cX+X²+XY)。令 c=1+(4π/log m)²>1，c→1。取 g=1−5e/2，a=5e/2−3e²/2，b=−3e²/2，故 P(ξ)=ξ³+gξ²−aξ−b。再令 p=−κ/(4(1−m))，q=8p+a，s=2cp+3q，d₁=cs，d₂=3cq/2+2s−ac/2。[Family](I41/Lower/Family.lean) 给出实际扰动

    X' = X − Y + (1+gρ)X² + aρ² XY + bρ³ Y²
    Y' = (1+gρ)c X + X² + (1+2gρ)XY + ρ²(d₁ X + d₂ X²)
    Ψ  = Y − (X²−c)/2
    Ψ' = 2(1+gρ)X Ψ + ρ²(d₁X + d₂X² − aX²Y − bρXY²).

先取同一个充分小的 h，再取一个通用的正截断参数 k 和同一个充分小的 ρ>0。只有初值标号 r 随环而变。两个小参数的顺序和量词见 `attain_family`。

## 中央段

记 B=(c+1)/2，z=1/(Y+B)，ξ=Xz/ρ，η=z/ρ²，R=z²Y'/ρ。取 D 使 ξ'=−D/(ρη)，有 dη/dξ=η R/D，D 的首项为 η+ρP。选 k>0 小于所有配对段上 P 的最小值，取 C=P+(max(k−P,0))³/k²。令 χ=η/C，y=χ+ρ log χ。正反函数 χ→max(y,0)，见 [Height](I41/Lower/Height.lean)。变换后的方程及极限为

    dy/dξ = (χ+ρ)(R/D−C'/C)
    dy₀/dξ = ξ/C−C' max(y₀,0)/C.

[Profile](I41/Lower/Profile.lean) 在 [−r,u] 上用原函数差，在两边外臂用 (ξ²−b₀²)/(2C)，其中 b₀ 分别为 −r 和 u。连接点一阶导数一致。极限图上总有 P>k 或 y>0，故 D/(χ+ρ)→C>0。[Tracking](I41/Lower/Tracking.lean) 用局部截断、Picard 存在和 Gronwall 估计得到整段跟踪。[Passage](I41/Lower/Passage.lean) 给出 ξ=±2 处的 η→(4−b₀²)/2。

## 外段与拼接

取 W=Ψ z²/ρ²。由 ρ²W=z−(1+X²)z²/2 得到外分支 z=(1+√(1−2(ρ²+(ρX)²)W))/(1+X²)。在 ξ=±2 处 W=η−2−ρ²η²/2。令 f=X²+2X+c，A=pX⁴+qX³+sX²。系数选择保证

    (f/2) A' − 2X A = d₁X + d₂X² − aX²(X²−c)/2.

[Line](I41/Lower/Line.lean) 用 X=t/(1−t²)²，−1<t<1，权重 (dX/dt)/(1+X²) 在两端趋于 0。这样可同时控制端点有界的 ρX 和内部趋于 0 的 ρX。[OuterLimit](I41/Lower/OuterLimit.lean) 与 [OuterTracking](I41/Lower/OuterTracking.lean) 证明 W 的外映射极限为 β↦−κ+mβ。[Seam](I41/Lower/Seam.lean) 核对两套坐标精确衔接。[Shooting](I41/Lower/Shooting.lean) 与 [Attainment](I41/Lower/Attainment.lean) 用实际连续位移和三个窗口的端点定号取根。

## 最小周期、双曲性与完整图

[Clock](I41/Lower/Clock.lean) 的 `Ride.join` 与 `Ride.closed` 还原正向实时间和最小周期。中间不命中高截面 X=0 且 z<1，故不同截面点给出不同轨道图像。沿轨道积分 div F 加全微分 3 d log z，绕闭轨时修正项抵消。中央段修正密度在配对区内部趋于 P'/P，在外臂内部趋于 0。[InnerIntegral](I41/Lower/InnerIntegral.lean) 证明有界收敛。外段极限积分为 log m。总极限 log(m P(−r)/P(u)) 在三个窗口均非零，见 `Chosen.transverse`。利用 [Physical](I41/Lower/Physical.lean) 中的 Floquet 乘子公式得到实际双曲性。

[Hemisphere](I41/Lower/Hemisphere.lean) 证明完整图恰为闭区间参数像，含两支共同的无穷远点。[Convergence](I41/Lower/Convergence.lean) 证明中央段收向该点，外段覆盖整条极限参数曲线，并控制反方向包含。`Plan.Close.hausdorff` 和 `sharp` 依次将结论还原到原坐标的球面 Hausdorff 距离与十二系数邻域。

## 实际六个符号与稳定性

[Stability](I41/Lower/Stability.lean) 从配对模型导数的符号直接判断极限修正散度积分。令 u 为配对点，J 为极限修正积分。缩放位移的导数为 (exp J−1)·r P(u)/(P(−r)h⁵)，最后一个因子严格为正。通过紧窗口上一致的符号传递和实际最小周期的散度公式，对同一个扰动场得到下表。

| 射击参数 r 的窗口 | 左端实际位移 | 右端实际位移 | 实际周期轨 |
| --- | --- | --- | --- |
| [1/10, 1/8] | 正 | 负 | 吸引 |
| [489/500, 49/50] | 负 | 正 | 排斥 |
| [1997/2000, 999/1000] | 正 | 负 | 吸引 |

这里的端点符号对应 `Plan.shoot`，稳定性对应原实时间 Floquet 乘子。射击参数 r 和实际返回截面输入 h 是两种不同的坐标。[Result](I41/Result.lean) 的 `signed_three_on_one_section` 用相同的三个轨道集合联系两者。

## 同一列场的原时间极限

[Periods](I41/Periods.lean) 先用标准族中心参数的 a(0)=0 排除基场附近逼近整图的周期轨。给定任意时间 M>0，从鞍结点的常值解出发，参数 ODE 在 [0,M] 上的一致连续依赖保证邻近场从鞍结点附近出发的解在整段内远离无穷远点。反向 Hausdorff 包含要求这两个邻域都被访问，故任意正周期都大于 M。直接得到近环的最小周期以及原截面的首次返回时间趋于无穷。

[Sequence](I41/Sequence.lean) 中的 `simultaneous_sequence` 先固定统一计数半径 r，再选取第 j 项的 h、ρ、系数距离和三条轨道的 Hausdorff 距离均小于 1/(j+1)。每一项属于同一构造族并带有三窗口定号、稳定性和真实首返。对每个 j，r 范围内两项计数均为三。三条轨道的图像分别收敛至完整图，三个实际最小周期均趋于无穷。
