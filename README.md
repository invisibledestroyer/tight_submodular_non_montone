# tight_submodular_non_montone

Lean 4 formalization of approximation guarantees for nonnegative submodular maximization under a single matroid constraint.

本项目对应研究稿 *Deterministic and randomized algorithms for submodular maximization under one matroid*。目标是在拟阵的独立集中最大化一个非负、允许非单调的次模函数。$C$ 表示由平衡多项式定义的近似阈值，形式化定义见 [Certificate.lean](Certificate.lean)。

## 证明进度

**随机算法的多项式查询紧界已证明。确定性算法的多项式查询紧界仍有一项分析前提。** 以下结果区分预言机查询次数、近似保证和总运行时间。

| 结果 | 入口 |
| --- | --- |
| 超过 $C$ 的近似比需要指数级期望函数值查询 | [Tight.partition_upper](Results.lean) |
| 固定密度列表的网格收敛性 | [Tight.FiniteLP.Densities.liminf](GridLiminf.lean) |
| 计算包含 $C$ 的任意给定精度的有理区间 | [Tight.Final.enclosure](RandomBracket.lean) |
| 随机多项式查询算法达到 $C-\varepsilon$，最优比的上确界为 $C$ | [Tight.Final.rand_common](RandomFamily.lean) |
| 确定性枚举程序返回可行集并达到 $C-\varepsilon$ | [Tight.Final.walkSet_spec](WalkTape.lean) |
| 确定性舍入的多项式查询界 | [WalkCounts.lean](WalkCounts.lean) |
| 确定性多项式查询紧界，依赖 FineEstimate | [Tight.Exec.DetOuter.common_of_fine](FairFine.lean) |

当前确定性枚举程序的整体查询上界为 $B_\varepsilon^n p_\varepsilon(n)$，见 [WalkGrowth.lean](WalkGrowth.lean)。要得到多项式查询保证，还需形式化 [FineEstimate 的分析推导](FINE-ESTIMATE.md)。总算术运行时间和位复杂度也尚未完成形式化。

## 构建和审计

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。工具链固定为 Lean 4.28.0，Mathlib 版本由 lake-manifest.json 锁定。首次获取依赖需要联网。

~~~sh
lake exe cache get
lake build
lake env lean FairAudit.lean
~~~

默认构建目标 Main3 覆盖全部 403 个本地模块。仅需复查确定性舍入和公平位耦合时，可用以下命令。

~~~sh
lake build FairAudit
lake env lean FairAudit.lean
~~~

[FairAudit.lean](FairAudit.lean) 会打印关键定理的类型与公理依赖。复查时应同时查看这两项。即使公理列表只含 Lean 的标准公理，定理签名仍可能显式要求尚待证明的命题。可对照[已保存的审计输出](FairAudit.txt)和[确定性算法说明](WALK-README.md)。
