# Related open questions and contributions

This file compares the collection with open questions and conjectural directions found in the cited literature. It distinguishes direct answers, results under hypotheses, special cases, extensions, and consequences derived during the comparison. It does not claim priority or peer-reviewed publication.

# 23 篇稿件与已有数学问题的对照

篇号依照 [v4.1 导读](pdf/guide.pdf)。下文按原作者提出的问题比较结论。标为“推论”的内容需要从稿中定理再走一步。这里核对的是命题的适用范围，未对 23 篇全文重新审稿，也不据此认定首证。

| 原问题 | 稿件 | 能给出的结论 |
|---|---|---|
| Pullagurla 的二元域打包问题 | 9、21、22 | 两道明列的开放题都有确定答案，允许不同输入编码时仍成立 |
| Pullagurla 的曲线亏格公式 | 8、9、21、22 | 解决最小亏格为 0、1 的全部情形及首个未决例子。二元域八路仍有两个可能值 |
| Shteinikov 的有理数乘积集估计 | 14 | 确定最优常数。混合乘法能量的最优常数也随之确定 |
| Klein–Metsch 的近似容斥问题 3 | 18 | 由插值公式推出并集大小之比的最大偏差，得到比原文更小且达到正确量级的上界 |
| Doerr 等、Martinsson 和 Kagey 的查询问题 | 20 | 固定颜色数的首项、颜色数等于位数时的下界、交集查询的首项均可由引理推出 |
| Cheon–Lee 的分因子打包问题 | 8、9、23 | 给出逐因子打包最优的一族情形，改进单个二元扩域的渐近密度上界 |
| Bachoc–Serra–Zémor 的等号分类 | 10 | 在几何整情形给出分类，另有对已证平方猜想的推广 |
| Murata–Pomerance 的素数阶猜想 | 4 | 改进早期无条件上界，仍未达到猜想量级 |
| Gillies 的梅森数素因子分布模型 | 5、6 | 在所引估计下确定候选权重和的极限，尚未得到真实素因子数的均值 |

## 1. 有限域中一次乘法能同时完成的乘积数

设 $m_{\min,q}(k)$ 是把 $k$ 个 $\mathbb F_q$ 上的乘积合并到一次 $\mathbb F_{q^m}$ 乘法所需的最小扩张次数。具体地，Pullagurla 要求两边用同一个线性编码 $\phi$，再由线性映射 $\psi$ 解码，满足

$$
\psi\bigl(\phi(x)\phi(y)\bigr)=(x_1y_1,\ldots,x_ky_k)
\qquad (x,y\in\mathbb F_q^k).
$$

允许两边分别用 $\phi_1,\phi_2$ 时，能选的编码更多。这个版本的不可能性也适用于原问题。

### 两道已回答的问题

Pullagurla 在[预印本 v2，第 7 节第 1、2 项](https://zenodo.org/records/24612510/files/rmfe-exact-small-tables.pdf#page=6)中分别列出下面两题。

**七个二元乘积的最小扩张次数为 16。** 原文定理 2(b) 和表 2 已给出十六次扩张的构造，最小值只剩 15 和 16。[第 21 篇定理 1.1](pdf/square.pdf)在两边共用编码时证明，$k\ge7$ 个输入列生成的空间 $X$ 满足 $\dim X^2\ge2k+2$。这里 $X^2$ 是所有两两乘积的线性张成。[第 22 篇定理 1.1、推论 4.1](pdf/seven.pdf#page=5)把次数下界推广到两边分别编码。因此两种约定下都排除了十五次扩张。

**当 $k\ge6$ 时，二元域上无法达到比率 $\frac{k}{m}=\frac12$。** [第 9 篇定理 1.1](pdf/even.pdf)对任意有限域给出精确判据。记 $N_q$ 为 $\mathbb F_q$ 上椭圆曲线的最大有理点数，则

$$
\text{在 }m=2k\text{ 时可以实现 }k\text{ 个乘积}
\quad\Longleftrightarrow\quad k\le N_q .
$$

必要性允许两种编码，充分性只需一种。由 $N_2=5$、$N_3=7$，二元域从 $k=6$ 起失败，三元域从 $k=8$ 起失败。[补充材料](https://zenodo.org/records/24612510/files/rmfe-exact-small-tables-v2.zip)的 bilinear_variant.md 第 3 节另留了两边分别编码的 $(6,12)_2$ 情形，ternary_results.md 第 3 节预期三元域从 $k=8$ 起失败。两者均由同一判据处理。

### 曲线亏格公式的适用范围

在[原文问题 3](https://zenodo.org/records/24612510/files/rmfe-exact-small-tables.pdf#page=2)中，$g_q(k)$ 是至少有 $k$ 个有理点的光滑射影几何整曲线在 $\mathbb F_q$ 上的最小亏格。作者根据小参数提出

$$
m_{\min,q}(k)=2k+g_q(k)-1.
$$

[第 8 篇定理 1.2](pdf/multiplication.pdf)和[第 9 篇推论 10.3](pdf/even.pdf#page=14)给出

$$
\begin{aligned}
m_{\min,q}(k)&=2k-1 &&(1\le k\le q+1),\\
m_{\min,q}(k)&=2k   &&(q+1<k\le N_q),\\
m_{\min,q}(k)&\ge2k+1 &&(k>N_q).
\end{aligned}
$$

前两行对应 $g_q(k)=0,1$。共用编码时第一行已见原文命题 6 和推论 7。允许不同编码时，原作者的补充材料只证明了 $2k-1$ 为素数幂的必要性，第 8 篇去掉了这个限制。

原文表 1 给出 $g_2(7)=3$、$g_2(8)=4$。七路结果验证了作者指出的首个未决例子。八路原有范围 $16\le m_{\min,2}(8)\le19$，现稿缩至

$$
18\le m_{\min,2}(8)\le19.
$$

公式预测 19。[第 22 篇命题 6.1](pdf/seven.pdf#page=6)只排除了固定七对输入列后再添一对的可能。若要否定公式在这一例的预测，需要在十八次扩张中给出共用编码的八路构造。

## 2. 有界高度有理数的乘积集与乘法能量

取非空集合 $A,B$，其中每个元素都是分子、分母都不超过 $H$ 的正有理数。乘法表中共有 $|A||B|$ 个位置，实际出现的不同数有 $|AB|$ 个。[Shteinikov 2017 年俄文原刊](https://www.mathnet.ru/eng/tm3770)第 252 页定理 2 给出

$$
|AB|\ge |A||B|\exp\left((-C+o(1))\frac{\log H}{\log\log H}\right).
$$

任意两集可取 $C=8\log 2$，同一集合可取 $6\log 2$。作者在第 257 页第 4 节开头明确指出尚可改进之处在常数，并在第 258 页式 (4.3) 给出 $C\ge4\log 2$ 的例子。

**最优常数为 $4\log 2$。** [第 14 篇定理 1.1，式 (1.1)](pdf/heights.pdf#page=2)取 $m=2$，得到

$$
\max_{A,B}\log\frac{|A||B|}{|AB|}
=\bigl(4\log 2+o(1)\bigr)\frac{\log H}{\log\log H}.
$$

即使限定 $A=B$，首项也不变。原作者留出了常数问题，没有把 $C=4\log 2$ 正式列为猜想。

**混合乘法能量的推论。** 原文第 253 页定理 3 对 $a_1b_1=a_2b_2$ 的有序解数 $E(A,B)$ 给出上界，指数中的常数为 $8\log 2$。第 14 篇式 (1.2) 取 $m=2$ 给出同一集合的最优常数 $4\log 3$。按商 $u=\frac{a_1}{a_2}=\frac{b_2}{b_1}$ 分类，记 $r_{A/A}(u)$ 为商等于 $u$ 的有序对数，则

$$
\begin{aligned}
E(A,B)&=\sum_u r_{A/A}(u)r_{B/B}(u)
\le \sqrt{E(A,A)E(B,B)},\\
\max_{A,B}\log\frac{E(A,B)}{|A||B|}
&=\max_A\log\frac{E(A,A)}{|A|^2}
=\bigl(4\log 3+o(1)\bigr)\frac{\log H}{\log\log H}.
\end{aligned}
$$

第二行第一个等号的反向不等式直接取 $B=A$。这也解释了单靠能量估计的损失。将最优能量上界代入 $|AB|\ge\frac{|A|^2|B|^2}{E(A,B)}$，指数常数仍为 $4\log 3$，多出 $4\log\frac32$。

## 3. Klein–Metsch 的近似容斥问题

**本次对照时由第 18 篇推出。** 考虑两列有限集合 $A_1,\ldots,A_n$ 和 $B_1,\ldots,B_n$，两个并集均非空。固定整数 $d>2$，取 $n>d$。按照 [Klein–Metsch 定理 4.2，第 267 页](https://msp.org/iig/2008/6-1/iig-v6-n1-p16-s.pdf#page=19)，假设

$$
\left|\bigcap_{i\in S}A_i\right|=\left|\bigcap_{i\in S}B_i\right|
\qquad(1\le |S|\le n-d).
$$

原文给出并集大小之比至多 $1+O_d(n^{d-1}2^{-n})$，在[第 5 节问题 3，第 269 页](https://msp.org/iig/2008/6-1/iig-v6-n1-p16-s.pdf#page=21)要求改进。由第 18 篇可得到上下同阶的估计

$$
\max\frac{\left|\bigcup_i A_i\right|}{\left|\bigcup_i B_i\right|}-1
=\Theta_d\left(n^{\frac{d-1}{2}}2^{-n}\right).
$$

例如 $d=3$ 时，最大偏差的量级是 $n\,2^{-n}$，原上界是 $O(n^2\,2^{-n})$。

[Jimbo–Maruoka 1996 年的论文](https://doi.org/10.1002/scj.4690270602)也研究了交集阶数与 $n$ 只差常数的情形。[出版方登记的摘要](https://api.crossref.org/works/10.1002/scj.4690270602)中公式的排版有疑点，原文指数 [to verify]。下文只比较 Klein–Metsch 明列的界。

### 并集之比与多项式逼近

取 $r=n-d$。记 $e_r(n)$ 为在整数点 $0,\ldots,n$ 上用次数至多 $r$ 的实多项式一致逼近 $\mathbf1_{\{t>0\}}$ 的最小误差。一次多项式 $\frac{t}{n}+\frac{n-1}{2n}$ 的最大误差为 $\frac{n-1}{2n}$，故 $r\ge1$ 时 $e_r(n)<\frac12$。

不妨设第一个并集较大。分别以两个并集为样本空间，在较小者中补入不属任何集合的点，使两个空间等大。各自均匀抽取一点，记它属于的集合个数分别为 $T_A,T_B$。由假设，

$$
\mathbb E\binom{T_A}{j}
=\frac{\sum_{|S|=j}|\bigcap_{i\in S} A_i|}{|\bigcup_i A_i|}
=\frac{\sum_{|S|=j}|\bigcap_{i\in S} B_i|}{|\bigcup_i A_i|}
=\mathbb E\binom{T_B}{j}\qquad(1\le j\le r).
$$

故次数至多 $r$ 的多项式在这两个分布下有相同的期望。应用最优逼近多项式，得到

$$
1-\frac{|\bigcup_i B_i|}{|\bigcup_i A_i|}
=\Pr(T_A>0)-\Pr(T_B>0)\le 2e_r(n).
$$

反过来，[第 18 篇定理 3.1 式 (3.2) 及证明](pdf/approximation.pdf#page=4)给出两个取值概率均为有理数的分布，前 $r$ 阶矩相同，在零点的质量分别为 $0$ 和 $2e_r(n)$。具体地，将该证明中插值测度 $\sum_t\lambda_t\delta_t-\delta_0$ 的正负部分别归一化即可。

给定 $t$，在 $\{1,\ldots,n\}$ 中均匀选一个 $t$ 元子集作为所属集合的下标。它包含指定的 $j$ 个下标的概率为 $\frac{\binom tj}{\binom nj}$。所以两边各阶交集的概率都满足要求。将所有概率通分，用相应数量的点实现每种下标子集，就得到有限集合的等号例子。于是

$$
\max\frac{|\bigcup_i A_i|}{|\bigcup_i B_i|}=\frac1{1-2e_r(n)}.
$$

### 固定 $d$ 时的量级

定理 3.1 在 $1,\ldots,n$ 中选 $r+1$ 个插值节点。记删掉的节点集为 $U$，则 $|U|=d-1$。保留全部节点时，节点 $t$ 在零点的拉格朗日插值系数绝对值为

$$
\prod_{\substack{1\le j\le n\\j\ne t}}\frac j{|j-t|}=\binom nt.
$$

删去 $u$ 会把保留节点的系数绝对值乘上 $\frac{|t-u|}{u}$。对 $t\in U$ 补入的项为零，对 $t=0$ 补入的项恰为一。由此，取 $Z\sim\operatorname{Bin}(n,\frac12)$，得到

$$
\begin{aligned}
\frac1{e_{n-d}(n)}
&=\min_{|U|=d-1}\sum_{t=0}^n\binom nt\prod_{u\in U}\frac{|t-u|}{u}\\
&=2^n\min_{|U|=d-1}\mathbb E\prod_{u\in U}\frac{|Z-u|}{u}.
\end{aligned}
$$

对任意这样的 $U$，由 Stirling 公式，
$\max_t\Pr(Z=t)=2^{-n}\binom n{\lfloor\frac n2\rfloor}\le\frac1{\sqrt n}$ 对充分大的 $n$ 成立。于是

$$
\Pr\left(\min_{u\in U}|Z-u|<\frac{\sqrt n}{8(d-1)}\right)
\le\frac14+\frac{d-1}{\sqrt n}\le\frac12 .
$$

在余下的事件上每个因子至少为 $\frac1{8(d-1)\sqrt n}$。因此期望至少为 $\frac12(8(d-1)\sqrt n)^{-(d-1)}$。

反向取 $U=\{\lfloor\frac n2\rfloor+1,\ldots,\lfloor\frac n2\rfloor+d-1\}$。此时

$$
\mathbb E\prod_{u\in U}\frac{|Z-u|}{u}
\le\left(\frac2n\right)^{d-1}\mathbb E\left(\left|Z-\frac n2\right|+d\right)^{d-1}
=O_d\left(n^{-\frac{d-1}{2}}\right).
$$

末步可将 $Z-\frac n2$ 写成 $n$ 个独立均值为零的随机变量之和，每项等概率取 $\pm\frac12$。展开 $2(d-1)$ 次矩后，出现恰好一次的下标使对应项期望为零，其余项至多有 $d-1$ 个不同下标。故该偶次矩为 $O_d(n^{d-1})$，由柯西不等式得到所需的 $d-1$ 次绝对矩估计。

综上，$e_{n-d}(n)=\Theta_d(n^{\frac{d-1}{2}}2^{-n})$。因此最大比值减去一等于 $\frac{2e_{n-d}(n)}{1-2e_{n-d}(n)}$，与 $e_{n-d}(n)$ 同阶。有限极值公式对 $1\le n-d<n$ 都成立，量级估计里的常数依赖于 $d$。原文问题 4 另要求沿用原作者的论证处理变动的 $d$，这里采用的插值论证没有回答这一问。

## 4. 猜色、称币和交集查询

在只反馈位置与颜色都猜对的个数的 Mastermind 中，设有 $n$ 个位置，每个位置有 $r$ 种颜色，下一次猜测可以依赖已经收到的回答。以下均要求每个目标都能被准确识别。

**从第 20 篇引理 2.1 推出经典模型的下界。** [引理原文](pdf/recovery.pdf#page=3)允许把目标限制在任意非空集合 $\mathcal S$ 中，不需要同篇定理 1.1 的字母表假设。每个位置加一个禁止猜测的新符号 $0$，而实际目标只取 $\mathcal S=\{1,\ldots,r\}^n$。这样所有经典猜测都合法。取每个叶子只剩一个目标，则均匀目标下确定性策略的平均查询数 $K$ 满足

$$
n\log r\le\frac K2\log\left(2\pi e\left(\frac{n^2}{K}+\frac1{12}\right)\right).
$$

一次回答只有 $n+1$ 种取值，由熵的链式法则 $K\ge\frac{n\log r}{\log(n+1)}$。把这个下界代入对数内，得到

$$
K\ge\frac{2n\log r}{\log\left(2\pi e\left(\frac{n\log(n+1)}{\log r}+\frac1{12}\right)\right)}.
$$

最坏情形下的次数至少为 $K$。以下是同一不等式的三个应用。

**固定 $r\ge2$。** 下界为 $(2-o(1))\frac{n}{\log_r n}$。[Jiang–Polyanskii 推论 6，第 8 页](https://arxiv.org/pdf/1712.02723v2#page=8)对完全图的笛卡尔幂给出相同首项的固定查询上界。因为两串的图距离等于 $n$ 减去匹配数，距离查询与猜色等价。故允许自适应时，最优最坏次数与均匀目标的最优平均次数都为

$$
(2+o(1))\frac{n}{\log_r n}.
$$

这给出 [Doerr 等第 4 节，第 15 页](https://arxiv.org/pdf/1207.0773#page=15)所问双色问题的答案。自适应无法把首项系数 2 降低任何固定比例。

**$r=n$。** [Martinsson 第 28–29 页](https://arxiv.org/pdf/2203.09496v4#page=28)预计最优次数渐近于 $cn$，其中 $c>1$。上式分母为 $\log n+O(1)$，故 $K\ge(2-o(1))n$。若 $c$ 存在，则 $c\ge2$。固定颜色数的上界不在 $r$ 上一致，不能令 $r=n$ 来证明极限为 2。

**交集查询和二元称币。** [Kagey 第 107 题](https://peterkagey.com/problems/107/)给定未知 $A\subseteq\{1,\ldots,n\}$，每次选择 $B$，只得到 $|A\cap B|$。用目标的指示向量，在 $B$ 内猜 1，在其余位置猜一个从不出现的符号，就得到这个回答。再添一个禁猜符号即可应用引理。由 $2^n$ 个可能目标得到同一双色下界。反过来，先问全集，再对每次双色猜测中猜 1 的位置集 $B$ 查询交集，由

$$
\#\{\text{匹配的位置}\}=n-|A|-|B|+2|A\cap B|
$$

恢复双色回答。故最少次数 $a(n)\sim\frac{2n}{\log_2 n}$。把奇、偶位置分开使用固定方案，再将所有查询按集合大小降序排列，仍有同一首项，且同时满足第 6 个相关问题的两种限制。每个 $n$ 的精确最优值仍要另求。

这个问题也可表述成 [Martinsson–Su 第 1.3 节](https://arxiv.org/pdf/2011.05921#page=4)的自适应二元称币问题。[Zixuan He 的公开预印本摘要](https://api.datacite.org/dois/10.5281/zenodo.25025836)已给出相同首项及更细的余项，并另有[受限交集查询的研究](https://api.datacite.org/dois/10.5281/zenodo.25066415)。这些表述共享同一个二元问题，不重复计算为独立首证。

## 5. 分因子打包的最优性和密度

[Cheon–Lee 完整版第 8 节第 (ii)、(iii) 项](https://keewoolee.github.io/assets/pdf/papers/C12.pdf#page=47)分别问逐因子独立打包能否做到最优，以及如何改进密度上界。下面的比较限于素域上的二次打包。

**无重因子商环的推论。** 设 $p$ 是素数，$f\in\mathbb F_p[t]$ 为无重因子的非常数多项式，各不可约因子的次数为 $d_j$。由中国剩余定理，

$$
\mathbb F_p[t]/(f)\simeq\prod_j\mathbb F_{p^{d_j}}.
$$

按[原文定义 3.1–3.2](https://keewoolee.github.io/assets/pdf/papers/C12.pdf#page=9)，各层可解码的元素对加减封闭，解码保持加减且满射，故可在第一层取素域线性截面，并将第二层解码线性延拓到整个环。相乘条件随即给出第 1 节的共用编码。反过来，取第一层为编码的像，第二层用给定线性解码，即得二次打包。

[第 8 篇定理 1.1](pdf/multiplication.pdf)及[第 9 篇定理 1.2、推论 1.3](pdf/even.pdf)给出，即使跨因子联合编码，最多也只能同时处理

$$
\sum_j\left\lceil\frac{d_j}{2}\right\rceil
$$

个素域乘积。达到这个数的充要条件是所有奇数 $d_j\le2p+1$，所有偶数 $d_j\le2N_p$。满足条件时，逐因子独立构造已经最优。特别地，当各 $d_j$ 相同，可在每个因子上重复同一方案，正合原文第 4.5 节的约定。

例如在 $\mathbb F_2[t]/(\Phi_{33}(t))$ 中，$2^5\equiv-1\pmod{33}$，且 $2^2\not\equiv1\pmod{33}$，所以 2 模 33 的阶为 10。由 $\varphi(33)=20$，有两个十次因子。每个都可处理 5 路，任意联合编码也至多处理 $5+5=10$ 路。若有多个因子各自达不到上面的界，一般情形中联合编码能否超过逐因子的最优值之和，仍不由这个判据决定。

**单个二元扩域的渐近界。** 记 $Q_d$ 为两边可以分别编码时一次 $\mathbb F_{2^d}$ 乘法能处理的最大二元乘积数。[原文例 5.7](https://keewoolee.github.io/assets/pdf/papers/C12.pdf#page=26)对共用编码给出的密度上界为 $\frac12+\frac1{2d}$。[第 23 篇定理 5.1](pdf/asymptotic.pdf#page=6)给出

$$
\limsup_{d\to\infty}\frac{Q_d}{d}\le\frac{5000000}{11864719}<0.42141749.
$$

渐近上界降低了约 7.86 个百分点。第 9 篇排除 $k\ge6$ 时恰好达到一半，第 23 篇还排除了无限逼近一半。最优渐近常数仍未确定。

## 6. 函数空间的乘积与小平方

**线性 Cauchy–Davenport 不等式的等号情形。** [Bachoc–Serra–Zémor 第 8 节末，第 28 页](https://arxiv.org/pdf/1501.00602v2#page=28)要求刻画达到等号的空间对。取几何整代数簇上的两个有理函数空间 $V,W$，维数分别为 $s,t\ge2$，记 $VW$ 为所有乘积的线性张成。

若 $\dim VW=s+t-1$，[第 10 篇定理 1.1](pdf/series.pdf)取 $\gamma=0$，得到两组基给出的联合射影像是一条亏格为零的光滑曲线。两组截面都是完备的，次数分别为 $s-1$ 和 $t-1$。定理未直接覆盖的 $s=t=2$、$W=cV$ 情形，取 $V$ 的两个基向量之比作参数，射影像即为射影直线。反过来，扩充到代数闭包，在射影直线上把这两套齐次多项式相乘得到次数 $s+t-2$ 的全部齐次多项式，维数恰为 $s+t-1$。这一分类限于上述几何整情形。

**平方猜想的推广。** [Bachoc–Couvreur–Zémor 猜想 2.2](https://arxiv.org/pdf/1709.00087v2#page=3)研究 $V=W$，原猜想已有 [Couvreur–Zémor 定理 1](https://arxiv.org/pdf/2408.00183v2#page=2) 的证明。第 10 篇允许两个不同空间。若 $W$ 不是 $V$ 乘以某个非零有理函数所得，且

$$
\dim VW=s+t-1+\gamma,\qquad 0\le\gamma\le\min(s,t)-2,
$$

则联合像是算术亏格至多为 $\gamma$ 的曲线，两个投影均双有理。[例 1.2](pdf/series.pdf#page=2)中两个空间都是 15 维，混合乘积维数 41，两个平方的维数却都是 42，均超过原平方定理的上限 $3\cdot15-4=41$。

[Tanısalı–Wessel 猜想 A](https://arxiv.org/pdf/2609.06822#page=3)另要求在 $V^2$ **内部**找到足够大的 Riemann–Roch 空间。第 10 篇对包住 $V$ 的空间给出余维估计，两者的包含方向不同。与算术亏格取到上界有关的特例已有 [Uyar 的导子论证](https://github.com/aliuyar1234/lean4-landmark-formalizations/blob/main/notes/lts-desk-notes/sections/small-squares-rr.tex)，这里不计为新解。

## 7. 梅森数的素因子

### 素数阶的计数

奇素数 $q$ 整除某个素数指数的 $2^p-1$，当且仅当 $\operatorname{ord}_q(2)$ 为素数。[Murata–Pomerance 第 9–10 页](https://math.dartmouth.edu/~carlp/PDF/murata4.pdf#page=9)猜测

$$
M(x)=\#\{2<q\le x:q\text{ 为素数且 }\operatorname{ord}_q(2)\text{ 为素数}\}
\sim c\frac{x}{(\log x)^2},\qquad c\approx0.53824.
$$

[第 4 篇定理 1.1](pdf/orders.pdf)的无条件上界是

$$
M(x)\le\bigl(e^{-\gamma}c+o(1)\bigr)\frac{x}{\log x\log\log x},
$$

其中 $\gamma$ 是欧拉常数。两文常数中的欧拉乘积相同，因为 $(\ell-1)(\ell^2-1)=(\ell+1)(\ell-1)^2$。与 [Pomerance 1986 年定理 4](https://math.dartmouth.edu/~carlp/PDF/paper56.pdf#page=10) 比较，省去一个 $\log\log\log x$ 因子。上界与猜想主项之比仍约为 $e^{-\gamma}\frac{\log x}{\log\log x}$，趋向无穷。第 4 篇第 6.1 节也说明，不带显式常数的量级可由 [Sgobba 定理 1](https://arxiv.org/pdf/2110.08911v2#page=2) 配合筛法推出。

### 候选因子的权重

[Wagstaff 1983 年第 385–387 页](https://doi.org/10.1090/S0025-5718-1983-0679454-X)陈述了 Gillies 对梅森数素因子个数的泊松分布猜想，并给出候选素数的启发式权重。改用第 5 篇的记号，固定 $0<a<b<1$，令 $\mathcal C(p)$ 包含满足

$$
q=kp+1,\quad p^{1+a}<q\le p^{1+b},\quad q\equiv\pm1\pmod8
$$

的所有素数 $q$，其中 $p$ 为素数。模型给每个候选赋予权重 $\frac2k$。在第 5 篇式 (3.1) 所引的 Hughes 估计下，[定理 4.2，式 (4.4)](pdf/candidates.pdf#page=8)给出

$$
\frac1{\pi(2X)-\pi(X)}
\sum_{\substack{X<p\le2X\\p\ \text{为素数}}}
\left|\sum_{q\in\mathcal C(p)}\frac2k-\log\frac{1+b}{1+a}\right|
\longrightarrow0 .
$$

所以模型给出的泊松参数确实描述了候选权重之和。对真实素因子数，还需要处理把 $\frac2k$ 换成 $\mathbf1_{\{q\mid 2^p-1\}}$ 后的和。[第 6 篇定理 1.2](pdf/residues.pdf#page=2)在同一假设及 $a=\frac1{16}, b=\frac18$ 下排除的超过 $26.616\%$ 是候选权重，不能直接换算成实际命中率。
