# 剩余命题 FineEstimate 的数学证明

**状态**　这是第 5 节的纸笔推导。下文的高斯比较和连续分布向有限整数分布的过渡尚未通过 Lean。[FairFine.lean](FairFine.lean) 定义了目标命题并证明它足以推出确定性多项式查询结论。[FairAudit.txt](FairAudit.txt) 保留了定理的原始签名。

## 目标及参数顺序

固定 $0<\delta<1$。先选 $\rho>0,B\in\mathbb R,K\in\mathbb N$，再给任意 $n,r,m$ 和 $n$ 个长度为 $r\ge1$ 的码字 $c_i$。不同码字的重合数至多为 $\rho r$。需要选正整数 $H,Q$ 和有限支持、关于零对称的整数分布 $a$，使得

$$
 H\le Kr,\qquad 4\sqrt r/H\le\delta/8,\qquad \mathbb E|a|/Q\le B.
$$

令每个位置和符号组成的格点 $j=(b,s)$ 各自独立地抽取 $a_j\sim a$，另取均匀整数 $t\in\{0,\ldots,2QH-1\}$。目标是对所有非负次模函数 $f$ 同时成立

$$
 \mathbb E f\left(\left\{i:\sum_{b=1}^r a_{b,c_i(b)}+t\ge QH\right\}\right)
 \ge (1-\delta/8)U,\qquad
 U=2^{-n}\sum_{S\subseteq[n]}f(S).
$$

这里 $Q$ 和标量分布的支持大小都允许依赖 $n,r,m$ 和码字。最终支持和分母上界中均无 $Q$。这一步自由度来自已验证的 [FairCoarse.lean](FairCoarse.lean) 和 [FairInteger.lean](FairInteger.lean)。

## 一、共同阈值下的高斯比较

取 $w=\delta/128$，$\rho=w^2$。给每个格点 $j$ 一个独立标准正态变量 $Z_j$，并定义

$$
 G_i=\frac{1}{\sqrt r}\sum_{b=1}^r Z_{b,c_i(b)},\qquad
 W_i=\sqrt{1-\rho}\,Z'_i+w Z'_0.
$$

右边的所有带撇号变量相互独立，也与 $G$ 独立。两向量的各分量方差都为 1。对 $i\ne j$，$G_i,G_j$ 的协方差是重合数除以 $r$，至多为 $\rho=\operatorname{Cov}(W_i,W_j)$。归一化码向量的内积恒等式见 [FairCodeVector.lean](FairCodeVector.lean)。

固定阈值 $t$。令 $\Phi$ 是标准正态分布函数，$\psi(s)=\Phi(\ell(s-t))$，$\ell$ 是正整数。以 $F$ 表示 $f$ 的多线性延拓，令 $g(x)=F((\psi(x_i))_i)$。对 $i\ne j$，混合偏导 $F_{ij}$ 是离散二阶差分的加权平均，故

$$
 g_{ij}(x)=F_{ij}((\psi(x_k))_k)\psi'(x_i)\psi'(x_j)\le0.
$$

写 $A=\operatorname{Cov}(G)$、$D=\operatorname{Cov}(W)$，令 $X_u=\sqrt{1-u}\,G+\sqrt{u}\,W$。在 $0<u<1$ 内有

$$
 \frac{d}{du}\mathbb E g(X_u)=
 \tfrac12\sum_{i,j}(D_{ij}-A_{ij})\mathbb E g_{ij}(X_u)\le0.
$$

具体地，先对 $X_u$ 求导。若 $W_i=\sum_k L_{ik} Z'_k$，对每个 $Z'_k$ 应用一维分部积分 $\mathbb E[Z h(Z)]=\mathbb E[h'(Z)]$，就得到
$\mathbb E[W_i g_i(X_u)]=\sqrt u\sum_jD_{ij}\mathbb E[g_{ij}(X_u)]$。对 $G_i$ 同理，系数为 $\sqrt{1-u}$。两式代回后对角项抵消，其余项非正。固定 $\ell$ 时 $g$ 和前两阶导数有界，正态变量一阶矩有限，故在任一紧子区间可把求导移入期望。端点由有界收敛处理。整个过程只用独立标量正态，不需要协方差矩阵可逆。

再令 $\ell\to\infty$。每个分量都以概率一避开固定阈值，$0\le g\le \max f$，所以
$\mathbb E f(\{i:G_i\ge t\})\ge\mathbb E f(\{i:W_i\ge t\})$。

## 二、把比较对象化成共同偏置

令 $T$ 独立且在 $[-w,w]$ 上均匀分布。给定 $T,Z'_0$，右侧是独立同偏置抽样，偏置为
$p=\Phi((wZ'_0-T)/\sqrt{1-w^2})$。正态密度至多为 1，$\mathbb E|Z'_0|\le1$，于是

$$
 \mathbb E|p-1/2|
 \le \frac{w+\mathbb E|T|}{\sqrt{1-w^2}}
 \le 4w.
$$

由 [FairChordIntegral.lean](FairChordIntegral.lean) 的 `integral_chord` 对应的不等式，对第一步的结果取平均得到

$$
 \mathbb E f(\{i:G_i\ge T\})\ge(1-8w)U=(1-\delta/16)U.
$$

## 三、同时适用于所有目标函数的有限整数近似

取
$$
 H=\left\lceil32\sqrt r/\delta\right\rceil,\quad
 K=\left\lceil32/\delta+1\right\rceil,\quad
 s=\frac{H}{w\sqrt r},\qquad B=\frac{32/\delta+1}{w}.
$$
由 $r\ge1$ 可知 $H\le Kr$、$4\sqrt r/H\le\delta/8$、$s\le B$。对任意正整数 $Q$，令

$$
 a_Q(z)=\operatorname{sgn}(z)\min\{Q^2,\lfloor sQ|z|\rfloor\}.
$$

这是奇函数，故 $a_Q(Z)$ 是有限对称整数分布，且 $\mathbb E|a_Q(Z)|/Q\le s\mathbb E|Z|\le B$。置

$$
 G_i^{(Q)}=\frac{\sum_b a_Q(Z_{b,c_i(b)})}{sQ\sqrt r}.
$$

每个固定 $z$ 满足 $a_Q(z)/(sQ)\to z$。对有限个格点和有限个坐标同时取极限，可得 $G^{(Q)}\to G$ 几乎处处。$T$ 独立且无原子，故以概率一，所有比较结果最终都保持不变。令 $E_Q$ 表示两个阈值集合不同的事件，由有界收敛，$\Pr(E_Q)\to0$。

选一个 $Q$ 使 $\Pr(E_Q)\le\delta/64$。这个事件只由码字、随机向量与阈值决定，和 $f$ 无关。由 [FairChord.lean](FairChord.lean) 中的 `point_le_four`，$0\le f(S)\le4U$。因此对所有 $f$ 同时有

$$
 \mathbb E f(\{i:G_i^{(Q)}\ge T\})
 \ge (1-\delta/16)U-4U\Pr(E_Q)
 \ge (1-\delta/8)U.
$$

最后，$sQ\sqrt r\,T$ 在 $[-QH,QH]$ 上均匀分布。除去概率为零的端点，$t=QH-\lceil sQ\sqrt r\,T\rceil$ 恰好均匀取遍 $0,\ldots,2QH-1$。整数分数与实阈值的比较等价于与其上取整的比较，得到所需的有限测试。$n=0$ 时两个集合始终为空，上述论证也成立。

## 形式化边界

纸笔推导的主要缺口是第一步的分部积分比较、第二步中的高斯条件分布和第三步的连续到有限联合分布转换。Lean 已证明共同偏置的弦不等式、有限整数细网格到粗网格的无维度损失，以及此后的截断、压缩、有理化和算法合成。这里用存在性选取 $Q$，没有给出在多项式算术时间内寻找它或求出正态积分的方法。
