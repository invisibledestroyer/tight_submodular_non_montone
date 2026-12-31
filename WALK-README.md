# 确定性算法的 Lean 核验

2026-12-29 · Lean 4.28.0 · Mathlib v4.28.0

**第 4 节的确定性舍入已证明多项式查询界。完整确定性算法的多项式查询紧界仍以第 5 节的一条期望估计为前提。**

对任意固定精度 $\varepsilon>0$，已实现的有限查询程序输出独立集 $I$ 并满足 $f(I)\ge(C-\varepsilon)f(O)$，其中 $O$ 是任一最优独立集。程序不读取 $O$。$C$ 取自 [Certificate.lean](Certificate.lean)。以下结论针对预言机查询，未核验总算术时间或位复杂度。

## 从哪里核对

| 问题 | 文件与定理 |
|---|---|
| 舍入怎样维持可行和保值 | [WalkRound.lean](WalkRound.lean) 的 `round_safe`、`round_pure` |
| 单次舍入发出多少查询 | [WalkCounts.lean](WalkCounts.lean) 的 `value_calls`、`independence_calls` |
| 实际程序达到什么近似比 | [WalkTape.lean](WalkTape.lean) 的 `walkSet_spec`、`walk_attain` |
| 整个枚举版的查询上界 | [WalkGrowth.lean](WalkGrowth.lean) 的 `walk_bound` |
| 已证明怎样压缩有理层 | [FairInteger.lean](FairInteger.lean) 的 `integer_grid` |
| 哪个前提还没有消去 | [FairFine.lean](FairFine.lean) 的 `FineEstimate`、`common_of_fine` 和[数学推导](FINE-ESTIMATE.md) |
| 最终签名与公理 | [FairAudit.lean](FairAudit.lean) 和 [Lean 输出](FairAudit.txt) |

## 第 4 节如何消除舍入里的指数开销

设输入是有 $D$ 个标号的正关联分布，边际 $x$ 满足拟阵的独立集多面体约束，且 $qx_i$ 都是整数。把原文的虚拟元素合并为一个松弛坐标 $\bot$，令

$$
 z_i=qx_i,\qquad z_\bot=qn-\sum_i z_i.
$$

只含原元素的子集 $S$ 具有容量 $q\,\mathrm{rank}(S)$，含 $\bot$ 的子集容量为 $qn$。程序的可行性测试把整数重数解释为带标号副本，调用拟阵打包程序。秩只出现在正确性证明中。

1. 从当前分数坐标中选一对，优先包括已标记的坐标。沿两个交换方向分别寻找最大可行整数步长。两端都可移动时，程序计算两个端点的全局期望并取较好者。正关联允许将选中的坐标脱钩，次模性保证沿交换方向的凸性。只要两个方向中有一个被阻挡，就可以直接寻找分隔紧集。
2. 若一步后有坐标变整，则从分数集合中删除。若没有，则阻挡下一单位移动的紧集将当前分数集合切成两部分。先处理较小一侧，再把同一全局状态交给另一侧。第一次递归的局部变动不破坏第二部分的边界条件。
3. 对 $m$ 个分数坐标，预算递推至多计入 $2m-1$ 个非空调用。小侧优先把端点同时需要展开的分数标记数限制到 $2\lfloor\log_2(n+1)\rfloor+2$。每次舍入对函数值与独立性测试的查询上界分别为

$$
 16D(n+1)^3,\qquad
 (2n+1)(2(q+1)+n+1)(nq)^2q(nq+1).
$$

[WalkPackStage.lean](WalkPackStage.lean) 验证每一轮的 $q$ 在输入规模和外层点之前就已固定。[WalkCandidate.lean](WalkCandidate.lean) 将上述舍入用于所有对角候选。旧版逐层合并的宽度反例见 [DetRoundNotes.md](DetRoundNotes.md)，适用于旧程序。

当稠密分布仍枚举全部独立门槛向量时，对固定正有理精度和费率 $w$，整个程序的上界为 $B_\varepsilon^n p_{\varepsilon,w}(n)$，其中 $B_\varepsilon=\max(1,\max_j N_j)$，$N_j$ 是第 $j$ 轮的稠密偏置分母乘积。这里的指数项来自稠密枚举。旧程序的舍入分析见 [DetRoundNotes.md](DetRoundNotes.md)。

## 第 5 节已经接通的环节

**由公平位产生共同偏置。** 取 $k$ 个独立的公平层副本和一个在 $0,\ldots,N-1$ 上均匀的共同门槛 $t$。对小偏置做与运算，对大偏置做或运算，递归处理剩余偏置。固定 $t$ 后第 $i$ 个边际为

$$
 2^{-k}\left\lceil 2^k x_i-t/N\right\rceil.
$$

对网格偏置 $Nx_i\in\mathbb Z$，再平均 $t$ 后边际恰好为 $x_i$。新分布保持嵌套与正关联。若每个公平层在所有非负次模测试下保留 $1-\delta$ 倍的独立期望，固定门槛后的损失因子是 $(1-\delta)^k$。偏置误差由稳定性估计控制，期望上界由逐一脱钩得到。单层大小 $D$ 变成 $ND^k$，$N,k$ 均按阶段固定。

**从整数分数构造公平层。** 显式贪心码给出对数维的非负单位向量。对码长 $r$ 和粗网格半宽 $H$，每个格点独立无偏舍入。零均值与二阶矩把码字分数的平均绝对误差控制在 $Q\sqrt r$ 以内。前缀链仿射下界在原门槛集合上处处取等，系数绝对值之和至多 $2\max f$。共同阈值因而使期望损失至多为 $4\sqrt r/H$ 倍的公平独立期望。这个界不含地面集大小 $n$。

**截断与有理权重。** 分开限制正、负部分的总量，超界时输出空集、全集或由一个共同公平位决定，保持单调和反号取补。维度为 $k$、总绝对值不超过 $Lk$ 的整数向量至多有 $(3\cdot2^L)^k$ 个。先把实概率按压缩标签合并并配对，再整体缩小、向下取整，把剩余质量平分给空集和全集。由 [FairRobustAssoc.lean](FairRobustAssoc.lean) 的关联裕量和 [FairFloorFinite.lean](FairFloorFinite.lean) 的误差界，边际仍精确为 $1/2$，正关联保持不变。若配对后有 $s$ 个标签，可取公共分母 $2(\lceil256s/\delta^2\rceil+1)$。这是对原稿有理化步骤的替代证明。有限权重网格的存在没有给出多项式时间筛选算法。

## 尚未形式化的步骤

要得到确定性多项式查询上确界 $C$，仍需要证明 [FineEstimate](FairFine.lean) 或给出别的方式满足 [FairSupply](FairSupply.lean)。本次路线中，缺少的是从高斯比较得到对所有非负次模函数统一有效的细网格整数分布。详细常数和量词顺序见 [FINE-ESTIMATE.md](FINE-ESTIMATE.md)。

`common_of_fine` 将这个前提写在函数参数里。公理列表中只出现标准公理并不会消去该参数。随机多项式查询紧界和查询困难性仍由 `rand_common`、`partition_upper` 给出。

## 如何复查

本次新增 89 个模块，按依赖使用本机已有缓存编译，最终入口检查 40 项声明，仅出现 propext、Classical.choice、Quot.sound。未从空缓存重建 Mathlib。

在仓库根目录运行以下命令可复查本节结果，首次获取依赖需要网络。

```powershell
lake exe cache get
lake build FairAudit
lake env lean FairAudit.lean
```
