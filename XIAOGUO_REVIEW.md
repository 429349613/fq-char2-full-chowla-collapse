# 《小果狂摘》完整双轨评级 · 特征 2 全空间 Möbius 与 Liouville Chowla（终稿候审版）

> **Skill 版本**：`v0.3.0` ｜ **依据规范**：`《小果狂摘》v2.1` ｜ **知识基准日**：`2026-12-08` ｜ **评估日期**：`2026-12-08` ｜ **评估署名**：`nap`
>
> **尺度说明**：**【主轨一】C 轴（项目与公共能力贡献）**满级 `C10`，按研究路线（R）与公共能力（O）记录已实现值与潜力值；**【主轨二】L 轴（纯数学原创增量）** **满级 20 级**（`L1 大白饭级` → `L20 地球爆炸级`），仅评价净原创数学突破；**B 轴（社会文化加值）**最高 `B+4`，仅参考 ProofAtlas Top 500 (`v36, status correction 4`) 校准知名度且独立于 L；**V 轴**标示证据层级（`V0–V7`）；**P 轴**标示行动优先级（`P0–P3`）。C 轴与 L 轴严格分轨、绝不相加。
>
> **阅读深度与实时查新状态**：本次评估通读 78 页完整终稿（[paper/main.pdf](paper/main.pdf) / [paper/main.tex](paper/main.tex)），同步复跑全部 4 套 Python 验证套件与 128 模块 / 1,438 条 Lean 4.36 编译及公理审计；前沿先验对照截至 `2026-12-08`（纳入 2026 年 10 月 OpenAI Family 007 整数二点普通平均 Chowla 与 2026 年 11 月 Alpöge / `lsernau/grh-lean` 的 RH/Dirichlet GRH Lean 形式化进展）。本评估由修稿协作者完成，属于候审自评，**不构成独立第三方复核（V4/V5）**。

- **一段话结论**：本候审定稿以完全初等方法（零 $\ell$-adic 上同调、零 Deligne/Weil 输入、零未证猜想），借特征 2 Frobenius 分拆与三步 Frobenius 范数立方湮灭在直达 $q = 2$ 的全部有限域 $\mathbb{F}_{2^r}[T]$（$r \ge 1$）上无条件以显式指数 $1$（$O_{q,\mathbf{h}}(n^{-1})$）证明任意阶 $L \ge 1$ 任意互异移位 Möbius Chowla 猜想，并利用“二次伸缩规范不变性”将全空间任意阶任意移位结果跨越至 $\mathbb{F}_2[T]$ 上的 Liouville $\lambda$ 函数（同步闭合短区间/各向异性盒、有界 ANF Sarnak、1 级 BDH 与全阶 Gowers $U^s$）；相比 Carmon（固定次数大 $q$ 极限）、Sawin–Shusterman（奇特征大 $q$ 上同调）、Klurman–Mangerel–Teräväinen（对数加权二点）及 2026 年 10 月 OpenAI Family 007（整数 $k=2$ 存在性指数 $c>0$），本工作填补了特征 2 任意有限域无权全阶 Chowla 与 $\mathbb{F}_2[T]$ 任意阶 Liouville $\lambda$ 猜想的空白，全 128 模块 / 1,438 条 Lean 4.36 定理及 4 套 Python 套件已自检通过，但仍待独立第三方专家核验形式化陈述与自然语言定界（`V2 + V3`，尚未落袋为安）。

**English summary.** This candidate release provides an elementary, unconditional, explicit-exponent-$1$ ($O(n^{-1})$) resolution of the complete arbitrary-order ($L \ge 1$), arbitrary-shift characteristic-$2$ Möbius Chowla conjecture over **every** finite field $\mathbb{F}_{2^r}[T]$ ($r \ge 1$, down to $q = 2$), four Crown-Jewel extensions for $\mu$ over $\mathbb{F}_2[T]$ (short intervals/anisotropic boxes, bounded-ANF Sarnak, level-$1$ Bombieri--Vinogradov / Barban--Davenport--Halberstam, and all-order Gowers $U^s$ + polynomial generalized von Neumann), and the complete general-$L$ Liouville $\lambda$ Chowla conjecture over $\mathbb{F}_2[T]$ via Quadratic-Dilation Gauge Invariance together with one-point $\lambda$ Crown Jewels B/C/D. All 128 Lean 4.36 modules (`Parts 1–28c`, 1,438 `#print axioms` checks) build with zero `sorry` under standard axioms only. Ratings remain provisional pending independent expert audit of statement alignment and analytic framing (`V2 + V3`, not yet `V4`/`V5`).

---

## 一、双轨看板（C 轴置前，L 轴在后，严禁相加）

| 【主轨一】C 轴 · 哥德巴赫/项目贡献（满级 C10） | 【主轨二】L 轴 · 纯数学原创增量（满级 20 级） |
| :--- | :--- |
| **🌳 园艺基建 · 特征 2 初等相消与形式化底座**<br>**已实现 `C6`（研究路线 R / 公共能力 O）**：建成可复现的 78 页单义符号终稿、4 套零失配纯 Python 验证套件，以及 128 模块 / 1,438 条零 `sorry` 标准公理 Lean 4.36 库（覆盖全域 $\mathbb{F}_{2^r}[T]$ 任意移位 $\mu$ Chowla、四大皇冠推论与一般 $L \ge 1$ 的 $\mathbb{F}_2[T]$ Liouville $\lambda$ Chowla）。<br>**潜力 `C7`（R / O）**：若经独立专家确认核心主定理陈述与论文完全对齐，并将 `Part27*`/`Part28*` 基础设施复用到一般 $\mathbb{F}_{2^r}[T]$ 的 $\lambda$ 移位拓展或相邻函数域解析数论问题，公共能力可进一步上行。对整数 1+1 哥德巴赫猜想仍**未建立**承重归约。 | **🍉 大西瓜档 · 特征 2 全域任意阶 Möbius & Liouville 坍缩**<br>**潜力 `L14–L16`（树上挂果，已确认 L 待独立复核）**：核心原创增量在于不依赖 $\ell$-adic 上同调、Deligne/Katz 层或高维机器搜索，纯初等地在特征 2 直达最小域 $q = 2$ 上以显式指数 $1$（$O(n^{-1})$）闭合**全部有限域 $\mathbb{F}_{2^r}[T]$ 上任意阶任意移位 $\mu$ Chowla**，并借**二次伸缩规范不变性**将其闭合至**$\mathbb{F}_2[T]$ 上任意阶任意移位 Liouville $\lambda$ Chowla**，同步拿下短区间、有界 ANF Sarnak、1 级 BDH 与全阶 Gowers $U^s$。`L14` 对应核心主定理独立核验通过后的稳健档位，`L15–L16` 取决于专家对纯初等三步 Frobenius 范数湮灭与二次伸缩规范机制的方法论独立性及可迁移性评价。 |

---

## 二、成果单元与复用关系（方法原创性不重复计分）

下列成果共享同一套特征 2 Frobenius 分拆 + 三步 Frobenius 范数立方湮灭 + 多纤维 van der Corput 发动机；核心方法增量只在主条目中计一次，其余条目按独立拓展边际与验证边界分列：

| 成果单元 | 类型 | 独立评级与边界说明 |
| :--- | :--- | :--- |
| **定理 1.5 / 8.19**：全域 $\mathbb{F}_{2^r}[T]$（含 $q=2$）任意阶 $L \ge 1$、任意互异混合移位 $\mu$ Chowla，$O_{q,\mathbf{h}}(n^{-1})$（`Part24*` + `Part27*`） | 新数学成果（核心主干） | **潜力 `L13–L15`**。纯特征 2 Berlekamp--Dalén 迹相位（零模 8 提升）+ 三步 Frobenius 范数局部 Walsh（$\alpha=1$，零 Weil/Deligne）+ 多纤维 VdC；对一切 $r \ge 1$ 与一切 $n \ge 1$ 无条件闭合。 |
| **定理 1.6 / 10.4**：$\mathbb{F}_2[T]$ 上任意阶 $L \ge 1$、任意互异移位 Liouville $\lambda$ Chowla，$O_{\mathbf{h}}(n^{-1})$（`Part28*`） | 新数学成果（核心闭合） | **潜力 `L12–L14`**（与上条合并时计边际突破，促成总族 `L14–L16`）。发现二次伸缩规范不变性（稀释因子对局部相位的畸变纯为二次型，三步差分零额外开销湮灭）并建立全局稀释移位 AP $\mu$ Chowla，无条件跨越 $\mu \to \lambda$ 鸿沟。目前形式化限于 $\mathbb{F}_2[T]$。 |
| **第 9 节**：$\mu$ 四大皇冠推论 A–D（短区间/各向异性盒、有界 ANF Sarnak、算术级数与 1 级 BDH $O(2^{R-n}+1/n)$、全阶 Gowers $U^s$ 与多项式广义 von Neumann，`Part25*`） | 新数学成果（系统推论） | **潜力 `L11–L13`**（建立在多纤维发动机之上）。首次在特征 2 直达 $q=2$ 将 Sarnak（有界 ANF）、1 级 BDH 与全阶 Gowers $U^s$ 统一到显式幂次衰减。目前仅 $\mathbb{F}_2[T]$。 |
| **定理 10.5**：单点 $\lambda$ 皇冠推论 B/C/D（有界 ANF Sarnak、1 级 BDH $O(2^{R-n}+\sqrt{R+1}/(n+1))$、全阶 $U^s$ 与广义 von Neumann）及 Frobenius 盒精确平方密度 $2^{-2\deg d}$（`Part26*`） | 新数学成果（单点推论） | **潜力 `L9–L11`**。诚实保留 4 项未解决边界：任意中心短区间/各向异性盒 $\lambda$、$L \ge 2$ 移位 $\lambda$ 推论 B/C/D、一般 $\mathbb{F}_{2^r}[T]$ $\lambda$ 形式化、以及 $\lambda$ BDH 误差收紧至 $O(1/n)$。 |
| **定理 1.1–1.3 与推论 1.4**：二点、$2^d$-超立方体与导数受限切片族偶数阶指数相消及 Rademacher 矩/对跖均匀分布 | 新数学成果（早期主干与切片精化） | **潜力 `L11–L13`**。定理 1.1 与 1.2(i) 的阶与衰减已被定理 1.5 涵盖；定理 1.3(i)–(iii) 与推论 1.4 保留在导数受限切片上的指数级衰减与精确对跖分布特征。 |
| **Lean 4.36 128 模块 / 1,438 条定理审计 + 4 套 Python 验证套件** | 形式化与独立审计（F） | **验证材料本身 `L0`**。不产生额外纯数学 L 加分；作为可复验公共能力底座，是本稿 `C6`（公共能力 O）的核心支撑，并提供强 `V3` 局部机械证书。 |

---

## 三、2026-12-08 前沿先验对照与上下锚

| 公开先验 | 已覆盖范围 | 本稿的精确新增与差异化 |
| :--- | :--- | :--- |
| **Carmon (2015)**（特征 2 大域 Chowla） | 固定次数 $n$、域阶 $q \to \infty$ 的特征 2 相关估计。 | 本稿反其道而行：**固定任意小域 $q = 2^r$（直达 $q=2$），令次数 $n \to \infty$**，完全不能借助大域相消。 |
| **Sawin--Shusterman (2022 / 2024)** | 奇特征且域阶充分大（$q > p^2 k^2 e^2$）的固定域多点 Chowla 与孪生素数，依赖重型 $\ell$-adic 上同调与强一致移位。 | 攻克奇特征方法失效的**特征 2**并直达最小二元域 $q = 2$，方法**完全初等**（无 $\ell$-adic 上同调），同时覆盖全阶 $\mu$（全域）与 $\lambda$（$\mathbb{F}_2[T]$）；但在移位一致性与素数相关上与 Sawin--Shusterman 形成互补，不涵盖素数对。 |
| **Klurman--Mangerel--Teräväinen (2023)** | 任意有限域 $\mathbb{F}_q[T]$ 上的**对数加权**二点 Chowla。 | 本稿给出**无权（普通平均）逐次数层**定量衰减 $O(n^{-1})$，且覆盖任意阶 $L \ge 1$ 与任意互异移位（包括 $\mu$ 与 $\lambda$）。 |
| **OpenAI Family 007（2026 年 10 月）** | **整数 $\mathbb{Z}$** 上无条件二点（$k=2$）普通平均 Liouville / Chowla，速率 $O(X/(\log X)^c)$（存在未明示绝对常数 $c > 0$），1,539 模块 Lean 4 形式化闭合。 | 整数上 $k \ge 3$ 普通平均 Chowla 仍公开；本稿在函数域 $\mathbb{F}_{2^r}[T]$ 给出**任意阶 $L \ge 1$** 与**显式指数 $1$**（换算 $X = q^n$ 即显式 $O(1/\log_q X)$）的完全初等闭合，并与整数高阶形成清晰对照（**严禁再笼统声称“整数 Chowla 完全公开”**）。 |
| **Alpöge / `lsernau/grh-lean`（2026 年 11 月）** | 经典 RH 与 Dirichlet $L$-函数 GRH 的完整 Lean 4 形式化证明（已由 Lean FRO / Mathlib Initiative 确认在标准公理下编译通过；人类理解与同行评审进行中）。 | 按 `2026-12-08` 事实基线，**不再以“无条件规避未证 GRH”作为卖点**。本稿的真实差异化优势在于：**纯初等人类可读短链路证明**（无需数十万行机器搜索或重型上同调）、直达最小域 $q=2$、显式指数 $1$、全阶 $L \ge 1$ 与轻量自包含的 128 模块 Lean 4.36 形式化。 |

**上下锚与改档条件。** 若独立专家确认 `Part27b2D` 与 `Part28c` 的主定理陈述与论文定理 1.5、1.6 逐字等价且无定义退化（例如 `moebius`/`lambda`、首一多项式空间、互异移位条件与常数依赖全部忠实），则 `L14–L16` 区间站稳；若发现某关键陈述在形式化与自然语言间存在隐藏缩限（例如仅对特殊移位子族有效或常数隐含依赖 $n$），则立即下调至实际闭合部分对应档位。反之，若二次伸缩规范不变性机制进一步打通特征 2 短区间 $\lambda$ 或启发奇特征小域纯初等突破，可复议上调。

---

## 四、B 轴、V 轴、P 轴与可复核证据

### 1. B 轴 · 额外社会文化影响（ProofAtlas Top 500 `v36, status correction 4` 校准）
- **参考锚点**：ProofAtlas Top 500 (`v36, status correction 4`) 收录 **#64 Chowla Conjecture / Liouville**（状态 `Open`，90% 置信区间 `[72.95, 99]`，LOFO `11`）与 **#67 Sarnak Conjecture**（状态 `Open`，90% 置信区间 `[68.95, 106]`，LOFO `61`）。
- **严格口径校准**：ProofAtlas Top 500 中函数域变体条目为 `0`。特征 2 函数域版本**不得继承**整数版 #64/#67 的完整知名度 $F$，外部榜单排位与纯数学增量 **L 档** 互不换算。截至 `2026-12-08`，本项目尚无独立第三方公共传播或广泛社会文化影响记录，故审慎定为 **`B = +0`（暂评）**，且 B 不计入 L。

### 2. V 轴 · 证据层级（完整链）
`V0 仅声称` → `V1 残稿计划` → **`[● V2 完整候选稿]`** → **`[● V3 局部证书]`** → `V4 独立复核` → `V5 主张级强验证` → `V6 同行评审发表` → `V7 广泛认可`

- **状态声明**：**尚未落袋为安**。尽管本稿全部核心主定理（含全域 $\mathbb{F}_{2^r}[T]$ 任意移位 $\mu$ Chowla、四大皇冠推论与 $\mathbb{F}_2[T]$ 任意阶 $\lambda$ Chowla）均已在 Lean 4.36 下以零 `sorry`、仅标准公理 `[propext, Classical.choice, Quot.sound]` 通过机械编译与公理审计（构成极强 `V3` 证书），但**独立第三方专家对 Lean 定理陈述与数学自然语言忠实度的核验尚未完成**，因此严禁标称 `V4` 或 `V5`。
- **前提状态**：本稿全部主定理均为**无条件定理**，不依赖任何未证猜想，亦不依赖 `Alpöge2026` 的 RH/GRH 形式化或 Weil/Deligne 上同调（仅定理 1.2(ii) 的谱比较常数 $c_d$ 使用了函数域有效 Chebotarev 定理，且正文 Remark 已显式隔离披露）。

### 3. P 轴 · 行动优先级（完整链）
**`[● P0 优先核验陈述忠实度与发布门槛]`** → `P1 独立复核通过后对外交付` → `P2 补全一般 F_{2^r} 的 lambda 形式化与剩余 4 项公开缺口` → `P3 归档`

- **P0 首要动作**：邀请未参与编写的函数域数论或形式化专家，从 `Part27b2D.thm_complete_char2_chowla_corr_Fq` 与 `Part28c.thm_complete_char2_liouville_chowla_corr` 两条顶层声明出发，逐字核对 `moebius`、`lambdaZMod2`、首一多项式有限集与互异移位前提是否与论文定理 1.5、1.6 及第 2 节符号表 100% 忠实，同时核查第 10 节 4 项公开缺口是否边界准确。

### 4. 本轮实测验证汇总

| 验证项 | 实测结果 | 覆盖范围 |
| :--- | :--- | :--- |
| **Lean 4.36 全量门禁** (`lake --wfail build` + `verify_axioms.py`) | 128 模块全部通过，1,438 条 `#print axioms` 仅含标准公理，0 `sorry`，0 警告 | `Parts 1–28c` 全部主干、推论与全域/Liouville 闭合 |
| **Python 4 套独立验证套件** (`run_all_fast.py` + `verify_part9/10/11`) | 全部 `EXIT=0`（13/13 快检 + Part 9 $\lambda$ + Part 10 $\mathbb{F}_2/\mathbb{F}_4/\mathbb{F}_8$ + Part 11 全局稀释 $\mu \to \lambda$） | 有限次数精确恒等式、局部 2D Walsh、三步立方湮灭与兼容元组计数 |
| **Tectonic / BibTeX 排版构建** (`paper/main.tex` → `paper/main.pdf`) | 78 页 PDF，`EXIT=0`，0 错误、0 未定义引用/文献、0 Overfull `\hbox` | Polymath8 体例第 2 节符号表、全篇单义符号消歧与完整第 10 节集成 |

**复现入口**：[论文 PDF](paper/main.pdf) · [LaTeX 源码](paper/main.tex) · [README](README.md) · [Lean 公理总表](lean/Char2Chowla/AxiomsCheck.lean)

---

> **免责声明**　本报告依据《小果狂摘》v2.1 框架由 AI 辅助整理，仅供科研分流、自我体检与同行讨论使用。所有评分档位与区间均为候审阶段性判断，将随先验查新、独立人工复核与形式化陈述审计动态更新。本报告与任何出版评价、录用标准、作者署名排序、个人绩效考核或科研经费分配完全无关，且不构成任何意义上的 V4 或 V5 独立同行复核背书。
