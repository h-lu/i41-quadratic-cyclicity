# 有限段与实际环重数

这里的目标为 `UpperWithMultiplicity`。v4 的主定理 1.1 及命题 3.1 已分别证明。前者按几何图像计数，后者陈述任意合适 C³ 闭合映射在完整 W 上的计重数界。对原十二系数场，已通过同一张首返图控制全部相关轨道的重数。

## 直接在水平零流线下方穿过鞍结点

本工程使用另一种证明获得 v4 式 (B) 的结论。没有使用或声称证明附录中 C⁴ 轨道正规形及其精确线性乘子。

* [Nullcline](I41/Finite/Nullcline.lean) 以 x = X + 1、z = n(x) − Y 为坐标，n 是水平速度为零的近支。两分量同时除以严格正的因子后，方程为 ẋ = z，ż = a(x) + b(x,z)z。中心场满足 a(x) = (1−x)x²、b(x,z) = −2+3x，标记的抛物线是 z = x²/2。
* [Box](I41/Finite/Box.lean) 取 r = 1/100，证明固定矩形 |x|、|z| ≤ r 上的统一符号、速度和三阶导数估计。若 a 全程严格正，则以 t = (x+r)/(2r) 为自变量。[Neck](I41/Finite/Neck.lean) 用两条屏障证明从开区间 (a(−r)/4, a(−r)) 出发的解存在于整个闭区间，满足 a(x)/4 ≤ z ≤ a(x)。[Flow](I41/Finite/Flow.lean) 通过参数 ODE 获得标量图在两端的光滑性。
* [Variation](I41/Finite/Variation.lean) 和 [Contraction](I41/Finite/Contraction.lean) 设 J 为入口高度的变分，以 J/a 的单调性和衰减估计控制两阶对数畸变。出口导数在 (0,a(0)/a(−r)] 内，两项畸变分别不超过 258/a(−r) 和 80000/a(−r)²。这里 a 的自变量均指 x。入口处 a(−r) > r²/2。
* [Focus](I41/Finite/Focus.lean) 在右半段比较 z 和 x²/2 ± ε，证明全部这些出口一致收敛至 r²/2，导数一致收敛至零。[Traversal](I41/Finite/Traversal.lean) 构造正向物理时间解，中间不再命中所选的右截面射线。

## 已完成的正则臂与拼接

[Arcs](I41/Finite/Arcs.lean) 在两侧均从无穷远图的面向固定内截面求解，右臂按时间反向。[Regular](I41/Finite/Regular.lean) 比较中心场的抛物线偏差和指数函数，证明两侧的 z 高度映射导数严格为负。[ArcTime](I41/Finite/ArcTime.lean) 恢复物理时钟，证明内部不命中右侧高射线。[Inverse](I41/Finite/Inverse.lean) 以隐函数定理在右侧局部反解，允许五参数一起变化。

[Distortion](I41/Finite/Distortion.lean) 逐项计算复合映射的两阶对数畸变。[Windows](I41/Finite/Windows.lean) 给出先固定放大闭窗口、再按任意正斜率上限收缩参数邻域的 `Marks.finite_passage`。通过颈区的条件为 a 在整个水平区间上严格为正。[Return](I41/Finite/Return.lean) 证明 `exists_ready`、`Return.traverse`，得到整个 W 上同一张真实首交映射和两项重数界。该映射在 W 上严格递增，像在右侧内窗口的内部。

## 已完成的轨道判据与重数对应

[FirstExit](I41/Capture/FirstExit.lean) 给出首个出界时刻与左导数判据。[Obstruction](I41/Capture/Obstruction.lean) 说明若从左面进入的周期轨避开侧壁、负高度部分且还要到达右方，则 a 不能有零点。假设有零点 ξ，以 x+z−ξ 的微分不等式证明首个到达 x=ξ 的时刻 z=0，于是该点为平衡点，矛盾。

[ToChart](I41/Capture/ToChart.lean) 和 [Cross](I41/Capture/Cross.lean) 从实际物理时间构造无穷远矩形里的通行。周期轨若进入右窗且避开上边界，首个出界只能在左面。[Capture](I41/Capture/Capture.lean) 由横截性证明一个周期内的命中集合有限。严格递增的映射将这个有限集合映入自身，故每个命中都是不动点，正向首次命中恰好给出最小周期。

[FirstReturn](I41/Capture/FirstReturn.lean) 把仿射截面参数 s 与高度增量 t 按 s=1/(h+t)−1/h 共轭，用实际解唯一性和双方的首次命中得出函数在邻域内相等。重数因而与完整 W 上的位移一样。[Multiplicity](I41/Capture/Multiplicity.lean) 把任意有限轨道集合送到互异的输入，以真正首返重数作权重。`located_bound` 适用于满足定位条件的每一整组周期轨，不要求预先给出有限基数。

## 已完成的球面定位

[Proximity](I41/Capture/Proximity.lean) 用连续的齐次二次式 2YW+W²−X² 在整张球面上测量抛物线偏差。有限矩形上的紧性给出侧壁排除和左面正向性。[ChartNear](I41/Capture/ChartNear.lean) 把偏差直接换成无穷远图中高度和参考高度之差的上界。[Seed](I41/Capture/Seed.lean) 利用反向包含找到右窗外的轨道点，再在高度足够大的闭区域内取 v 的最小值。该最小值只能在截面上。由此得到五参数标准族无条件统一计重数界 `canonical_count`。

[Clip](I41/Capture/Clip.lean) 证明 `lemma_2_4`。先固定窗口及有限段映射，再任选两个正的速度阈值和正的高度阈值。足够近的实际轨道有唯一的输入，输入和出口都在内窗口，且中心高度及最小速度严格低于指定阈值。截短区间只用于定位。

## 原坐标及十二系数的局部归约

[Slice](I41/Reduction/Slice.lean) 取六个确定二次多项式的点。未知量为平移 c、L−I 的两列、ν−1 及五个参数的增量。在六点上令 ν Hθ(Lp+c)−L F(p) 为零。[Linearization](I41/Reduction/Linearization.lean) 逐项计算任意方向的导数，解出核为零，故十二维上可逆。隐函数定理给出附近存在且局部唯一的参数组，参数在基点光滑。[Affine](I41/Reduction/Affine.lean) 给出真正的仿射等价、正时间缩放与整个平面的等式。

[Transport](I41/Reduction/Transport.lean) 先用固定变换在紧半球上的一致连续性，再用移动仿射变换一致趋于恒等，传递两个方向的距离界。这里仅需对每个正容差给出统一正半径。[Upper](I41/Reduction/Upper.lean) 用仿射与正时间变换下的重数不变性接回全部十二系数。[Independent](I41/Independent.lean) 对每个有限子集用每条环重数至少一控制基数。若几何基数为三且其中某个重数大于一，则总重数至少四，矛盾。结合实际构造，下确界定义的两种环性都等于三。

## 单一物理截面

[Flights](I41/Reduction/Flights.lean) 证明仿射变换与正速度缩放保持整段正时间轨迹、此前不碰截面及局部首返。[Shared](I41/Reduction/Shared.lean) 的 `common_first_return` 在原十二系数空间先固定矩形、截面窗口与正的 Hausdorff 半径，再对每个场选取一组变换及公共参数。结论同时适用于该场的所有近周期轨。每个输入都在完整 W 内，对应第一次返回位移的零点。在其邻域，对应原始截面上的光滑首返芽。每个近周期轨的重数有限，因此自动孤立。如果没有这样的周期轨，则不强求颈区可通行。只要有一条，整张 W 上都有正时间首交轨迹，斜率对数与位移的计重数界分别为二和三。

[Jacobian](I41/Reduction/Jacobian.lean) 对正文给出的参数化本身求 Fréchet 导数。列依次为两个平移、四个线性方向 (X,0)、(Y,0)、(0,X)、(0,Y)、时间缩放及 A、C、μ₁、μ₂、μ₃。行在两个分量中各按 1、X、Y、X²、XY、Y² 排列。[Determinant](I41/Reduction/Determinant.lean) 把整数矩阵 J 的计算化为 E(RJ)=U。E、R、U 是三角矩阵，行列式分别为 48、1、144。候选矩阵由本地符号运算得到，全部矩阵等式、三角性、行列式和系数对应均在 Lean 内核中验证。

[Closed](I41/Circuit/Closed.lean) 以顶端通行轨道为上边界定义闭块，证明它紧致。矩形中的任何通行轨道都位于这条轨道之下或与它重合。因此用较宽矩形定义的通行和定义 2.1 的通行等价。[Zeros](I41/Reduction/Zeros.lean) 进一步证明对实际的闭合过渡，完整 W 中每个零点都产生原坐标中的唯一孤立周期轨。这个反向结论没有把任意 W 零点预先限定在给定的更小球面邻域。位移的导数为 1 减 Floquet 乘子，对数斜率正负分别对应排斥和吸引。
