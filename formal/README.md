# I₄¹ 的独立证明

这是 2026 年 12 月 19 日 40 页公开 v4 的 Lean 工程，论文基线提交为 `1d7f9189ac4568e9469101b822aff65da05ccff9`。旧任务所称“定理 11／1.1”按内容对应 v4 第 2 页 **Theorem 1.1**。12 月 12 日的 37 页稿与公开 v4 均以 1.1 编号。旧补充材料的 Theorem 1 和 v4 附录 C 的 Theorem C.1 属于四环共存问题，在本工程范围之外。三版的 `thm:main` 源码块逐字节一致，见 [版本与页码核对](evidence/versions.txt)。

## 读法

从 [Result](I41/Result.lean) 的 `I41.local_result` 开始。上界对一个开系数邻域、一个统一球面半径以及其中每个更小正半径成立。几何计数和首返重数之和均至多三。若有三条，则均双曲。下界在每个系数邻域及每个正半径内给出同一个实二次场的三条互异双曲环，按射击窗口顺序分别吸引、排斥、吸引。两种局部环性均等于三。`I41.signed_three_on_one_section` 进一步给出实际三窗口定号与完整 W 上的取等。

| v4 位置 | 定义与结论 |
| --- | --- |
| 式 (1.1)–(1.3) | [Problem](I41/Problem.lean) 中的 `base`、`graphic`、`distanceToGraphic`、`n`、`cyclicity`。12 个实系数，周期轨图像集合，双向 Hausdorff 距离 |
| 两种孤立性 | [Isolation](I41/Isolation.lean) 的 `meeting_iff_limit` 证明“邻域不容纳另一条完整周期轨”和“开邻域与其他周期轨都不相交”等价。`meeting_version` 按后一表述给出上界与同场三环 |
| 完整标记图 | [原时间半轨和端点](I41/Marked/Branches.lean)、[有限点和无穷远点](I41/Marked/Vertices.lean)、[赤道相切恰好二阶](I41/Marked/Contact.lean) |
| 第 2 页主定理，第 3 页的重数说明 | [Independent](I41/Independent.lean) 中的 `theorem_1_1_direct`、`upper_with_multiplicity`、`exact_nearby_with_multiplicity`，[相容度量](I41/Compatible.lean) 与 [双向包含充要条件](I41/Hausdorff.lean) |
| 第 2 节 | [原参数化行列式等于 3](I41/Reduction/Jacobian.lean)、[真实通行和开区间 W](I41/Circuit/Interval.lean)、[闭块等价](I41/Circuit/Closed.lean)、[定位](I41/Capture/Clip.lean) |
| 第 2–3 节 | [共同原坐标首返截面](I41/Reduction/Shared.lean)、[零点与实际周期轨](I41/Reduction/Zeros.lean)、[有限段和十二系数归约](FINITE-PLAN.md) |
| 命题 3.1 | [proposition_3_1](I41/Count/Proposition.lean) 对固定畸变界和所有允许的 C³ 闭合函数证明整个 W 上 ℒ 和 Δ 分别至多二重、三重。[计重数证明](COUNT-PLAN.md) 和 [首个非零导数的阶数之和](I41/Count/Orders.lean) |
| 第 6 节达界 | [实际扰动族与三窗口](LOWER-PLAN.md)、[稳定性](I41/Lower/Stability.lean)、[同截面同时取等](I41/Realization.lean) |

[实际首返重数](I41/ReturnOrders.lean) 以 `actual_order_sum` 逐环识别首个非零导数，并给出同一截面上的求和等式。[原时间周期](I41/Periods.lean) 证明基场没有充分靠近完整图的周期轨，且邻近场与轨道同时收敛时最小周期趋于无穷。[达界序列](I41/Sequence.lean) 的 `simultaneous_sequence` 在统一的正计数半径下给出一列场，每一项都有完整三环、实际首返和三组最小周期参数化。三环各自收敛到同一幅完整图。

有限段直接在水平零流线下方作屏障和变分估计，得到式 (B) 所需的实际过渡和统一畸变界。此路线未形式化原文附录的 C⁴ 轨道正规形及其精确乘子。这个独立包没有旧 I₄¹ 工程或公开环巢库依赖，作者授权复用的通用 ODE 和首返引理已附源码。详见 [复用清单](REUSE.md)。

## 重跑

安装 Lean 工具链管理器 elan、Git、Python 3 和 Bash。首次解包后可用 `lake exe cache get` 取得锁定的 Mathlib 编译缓存。已有完整依赖缓存时可直接离线运行。

```sh
sha256sum -c evidence/local.sha256
./check.sh
```

`check.sh` 使用 Lean 4.36.0，核对源码和九个依赖仓库的锁定版本，构建 [独立入口](I41.lean)，逐项核对 [Verify.lean](Verify.lean) 的传递公理，再从每个本地声明追踪实际依赖，最后用 `lake env leanchecker --fresh --verbose I41` 从空环境重放整个导入闭包。允许的基础公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。可另运行 `lake env python3 -B tools/replay_modules.py`，逐个子模块在独立进程中重放。上述检查器不进入证明的导入闭包。

以独立入口为根的本地模块共 134 个，外部数学依赖限于 Mathlib 及其锁定依赖。建议再用下面两个命令，从导入者的角度核对主定理和承重步骤。

```sh
./tools/proof-paths.sh
./tools/check-contract.sh
```

[依赖追踪](tools/ProofPaths.lean) 逐项读取 18 个定理的证明项和类型，核对它们实际引用的声明、模块和公理。[独立使用示例](tools/Contract.lean) 只导入 `I41.Local`，用十二个实数重新写出向量场、两支闭包、非恒定周期解和双向距离。四项核对覆盖逐系数开盒中的几何与重数上界、同场三环在任一点的双曲首返、有限段受阻或完整 W 正时间首交的二分，以及对一般 C³ 闭合函数的阶数和上界。第二条命令编译这个文件，并把它连同其全部导入送入空环境重放。

Lean 4.36.0 在这台机器上把许多模块交给同一个非 `--fresh` 进程时，曾以状态 139 退出。这里的整库重放使用 `--fresh` 从空环境开始。附加的逐模块重放每个模块启动一个进程，两项检查独立报告结果。
