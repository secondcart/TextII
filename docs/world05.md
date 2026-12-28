# 第5回　恒真式と推論

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

「4 の倍数ならば偶数である」とき、偶数だと分かった数は必ず 4 の倍数でしょうか。

全21問。推論を支える前提と結論を区別し、真理値表から反例を探します。第14・16・21問には、Lean の模範解答とは別に開ける紙の課題の解答例があります。

[補助教材](../Test/World05Axioms.lean) では、含意の計算結果や、各定理の証明がどの公理に依存するかを確かめられます。

## 第1問　排中律で示すパースの法則

命題変数にどのような真理値を割り当てても真になる論理式を**恒真式**といいます。今回は、含意が三つ重なったパースの法則 `((P → Q) → P) → P` を扱います。

一番外側の含意に注目しましょう。仮定 `(P → Q) → P` は「`P → Q` を示せば `P` が得られる」と読めます。では、`P` が成り立たない場合、`P → Q` はどうなるでしょうか。第3回第1問の「偽の仮定を持つ含意」を思い出してください。

ここでは `P` を判定する方法を仮定していません。第2回第6問と同じく、`by_cases hp : P` は排中律を使って場合を分けます。

```lean
example (P Q : Prop) : ((P → Q) → P) → P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`(P → Q) → P` を仮定し、排中律で場合を分けます。`P` が成り立つ場合は、それが結論です。

`¬ P` が成り立つ場合は、まず `P → Q` を示します。一時的に `P` を仮定すると `¬ P` と矛盾するので、`Q` が従います。これで `P → Q` が示せたので、最初の仮定から `P` が得られます。

`intro hpos` で仮定した `P` は、`P → Q` を証明する間だけ使いました。最後に結論の `P` を与えるのは、`apply h` で使った最初の仮定です。

### 通常の Lean での補足

証明の冒頭に `classical` と書くと、その証明の中で任意の命題に古典論理による判定を与えられます。例えば `P` の判定を仮定せずに `if P then ... else ...` と書くときに使えます。この問題の `by_cases` はそのまま使えるので、ゲームで `classical` を入力する必要はありません。

### Lean での証明

```lean
example (P Q : Prop) : ((P → Q) → P) → P := by
  intro h
  by_cases hp : P
  exact hp
  apply h
  intro hpos
  exfalso
  exact hp hpos
```

</details>

## 第2問　真理値表を計算する：Bool と decide

`Bool` の値 `true` と `false` を使って、含意の真理値を計算します。`TextII.implicationBool p q` の定義は `!p || q` です。`!` は否定、`||` は「または」を表します。

| `p` | `q` | `p → q` |
| --- | --- | --- |
| `true` | `true` | `true` |
| `true` | `false` | `false` |
| `false` | `true` | `true` |
| `false` | `false` | `true` |

ゴールには、表の上から順に四つの等式が `∧` で並んでいます。式の計算結果は `Bool` の値で、その値が表の値に等しいという主張は `Prop` です。各行の等式を `decide` で確かめましょう。

```lean
example : TextII.implicationBool true true = true ∧
    TextII.implicationBool true false = false ∧
    TextII.implicationBool false true = true ∧
    TextII.implicationBool false false = true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
含意を破るのは前提が真で結論が偽の一行だけです。前提が偽の二行で含意が真になるのは、前提が満たされたときの約束には違反しないからです。

### Lean での証明

```lean
example : TextII.implicationBool true true = true ∧
    TextII.implicationBool true false = false ∧
    TextII.implicationBool false true = true ∧
    TextII.implicationBool false false = true := by
  constructor
  decide
  constructor
  decide
  constructor
  decide
  decide
```

</details>

## 第3問　含意は一般には恒真式ではない

「どんな命題 `P` と `Q` を選んでも `P → Q` が成り立つ」という主張に、反例を一つ挙げましょう。第2問の表のどの行が使えるでしょうか。

ここからは命題を扱います。Lean では真の命題を `True`、偽の命題を `False` と書き、`True.intro` は `True` の証明です。

```lean
example : ¬ (∀ P Q : Prop, P → Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`P` に `True`、`Q` に `False` を入れると、仮定から `True → False` が得られます。これに `True.intro` を渡すと矛盾します。全称命題を否定するには、含意が破れる一行を見つければ十分です。

### Lean での証明

```lean
example : ¬ (∀ P Q : Prop, P → Q) := by
  intro h
  apply h True False
  exact True.intro
```

</details>

## 第4問　含意と選言：構成的な方向

第3回第3問で `(P → Q) ↔ (¬ P ∨ Q)` を証明しました。今回は右から左の向きに注目します。すでに与えられた選言を `rcases` で分けると、それぞれの場合にどうやって `Q` を示せるでしょうか。

```lean
example (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P を仮定します。¬P または Q のうち、¬P が成り立つ場合は矛盾して何でも導け、Q が成り立つ場合はすでに結論です。与えられた選言だけを分けるので排中律は使いません。

### Lean での証明

```lean
example (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  intro h hp
  rcases h with hnp | hq
  exfalso
  apply hnp
  exact hp
  exact hq
```

</details>

## 第5問　二重否定の除去と導入

`¬ ¬ P` は `(¬ P) → False` という意味です。二重否定を外すときには背理法を使います。逆に、`P` に二重否定を付けるときには、否定の定義だけで進められます。

```lean
example (P : Prop) : (¬ ¬ P) ↔ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順方向では `¬ ¬ P` を仮定します。もし `¬ P` なら矛盾するので、古典論理の背理法 `by_contra` により `P` が従います。ここで排中律を使っています。

逆方向では、`P` の証明を `¬ P` の証明に渡すと矛盾します。これで `¬ ¬ P` が示せるので、この向きに排中律は要りません。

### Lean での証明

```lean
example (P : Prop) : (¬ ¬ P) ↔ P := by
  constructor
  intro h
  by_contra hp
  exact h hp
  intro hp hnp
  exact hnp hp
```

</details>

## 第6問　連言の否定：構成的な方向

第2回第7問の De Morgan の法則から、`¬ P ∨ ¬ Q` を使って `¬ (P ∧ Q)` を示す向きを取り出します。第4問と同じく、場合分けの根拠は仮定の中にあります。

```lean
example (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`P ∧ Q` からは `P` と `Q` の両方を取り出せます。与えられた選言の左の場合は `P` と `¬ P` が、右の場合は `Q` と `¬ Q` が矛盾します。この向きには排中律は要りません。

第2回第7問の `TextII.deMorganAnd` では、逆に `¬ (P ∧ Q)` から `¬ P ∨ ¬ Q` を示すときに排中律を使いました。

### Lean での証明

```lean
example (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  intro h hpq
  rcases hpq with ⟨hp, hq⟩
  rcases h with hnp | hnq
  apply hnp
  exact hp
  apply hnq
  exact hq
```

</details>

## 第7問　De Morganの法則：選言の否定（復習）

第2回第8問で示した、選言の否定についての De Morgan の法則を復習します。両方向の証明を自分で組み立て、どこで仮定から選言を作り、どこで選言を分けるかを見てみましょう。

```lean
example (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`P ∨ Q` が成り立たないとします。`P` だけでも、`Q` だけでも選言を作れるので、`P` と `Q` はどちらも成り立ちません。

逆に `¬ P` と `¬ Q` が分かれば、`P ∨ Q` のどちらの側からも矛盾します。両方向とも、選言を作る操作と分ける操作で証明でき、排中律は要りません。

### Lean での証明

```lean
example (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  intro h
  constructor
  intro hp
  apply h
  left
  exact hp
  intro hq
  apply h
  right
  exact hq
  intro h hpq
  rcases hpq with hp | hq
  exact h.1 hp
  exact h.2 hq
```

</details>

## 第8問　同値と双方向の含意：証明項で組み立てる

外側の同値を `constructor` で二方向に分けます。内側では、同値から `.mp` と `.mpr` で、連言から `.1` と `.2` で、それぞれ二つの含意を取り出せます。

取り出した二つの証明は、もう一度ゴールを分けずに `⟨ , ⟩` で一度に組み立てましょう。どちらの向きの含意を先に置けばよいでしょうか。

```lean
example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同値の証明から、順方向と逆方向の含意を一つずつ取り出せます。この二つを同じ順序で組にすると同値の証明に戻せます。

### Lean での証明

```lean
example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  constructor
  intro h
  exact ⟨h.mp, h.mpr⟩
  intro h
  exact ⟨h.1, h.2⟩
```

</details>

## 第9問　前件肯定：後ろ向き推論

前件肯定（modus ponens）は、P と P → Q から Q を導く正しい推論です。ゴールから逆向きに、どの前提があれば結論が得られるか考えます。

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
Q を求めて P → Q の方を先に見ると、何があれば十分かが分かります。このように結論から必要な前提へさかのぼるのが後ろ向きの推論です。

### Lean での証明

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq
  exact hp
```

</details>

## 第10問　前件肯定：前向き推論

第9問と同じ命題を、あえて別の方法で解きます。`apply hpq at hp` は仮定 `hp` に含意 `hpq` を適用します。この単純な例では `hp : P` が `hp : Q` に置き換わり、ゴール Q は変わりません。

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P の証明に含意を適用すると Q の証明に変わります。仮定欄で同じ名前が残っていても、それがどの命題の証明であるかは変わりました。

### Lean での証明

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq at hp
  exact hp
```

</details>

## 第11問　前件肯定：have で元の仮定も残す

今回は結論 Q だけでなく、もともとの P の証明も必要です。`have` を使い、新しい仮定 `hq` を得た後も `hp` を残します。`hpq hp` は含意の証明に前件の証明を渡して得られる後件の証明です。

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : P ∧ Q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
元の P と、それから導いた Q が両方必要です。Q に新しい名前を付けて P を残せば、最後に二つの証明を組にできます。

### Lean での証明

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : P ∧ Q := by
  have hq : Q := hpq hp
  constructor
  exact hp
  exact hq
```

</details>

## 第12問　前件肯定を恒真式として表す

二つの前提 A と A′ から B を導く推論の妥当性は、古典命題論理では (A ∧ A′) → B が恒真であることと対応します。前件肯定そのものを一つの命題として証明しましょう。

```lean
example (P Q : Prop) : (P ∧ (P → Q)) → Q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P と P → Q を一組にしても、推論の中身は同じです。第二成分の含意に第一成分の証明を渡せば Q が得られます。

### Lean での証明

```lean
example (P Q : Prop) : (P ∧ (P → Q)) → Q := by
  intro h
  rcases h with ⟨hp, hpq⟩
  exact hpq hp
```

</details>

## 第13問　後件否定：対偶による推論

後件否定（modus tollens）は P → Q と ¬ Q から ¬ P を導く推論です。ゴールは否定なので P を仮定し `False` を示します。一般の古典的背理法を使う必要はありません。

```lean
example (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`P` が成り立てば `P → Q` から `Q` が従うはずですが、`¬ Q` に反します。したがって `¬ P` です。否定の定義に従って `P` を仮定し矛盾を導いたので、排中律は使いません。

### Lean での証明

```lean
example (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  intro hp
  apply hnq
  apply hpq
  exact hp
```

</details>

## 第14問　誤った推論：後件肯定の反例

`P → Q` と `Q` から `P` へ戻る推論を**後件肯定**といいます。この推論がいつでも正しいと仮定して、反例を一つ探しましょう。第3問で全称仮定に二つの命題を渡した方法が使えます。

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`P` が偽、`Q` が真のとき、`P → Q` と `Q` は両方とも真ですが、結論の `P` は偽です。したがって後件肯定は一般には使えません。

例えば、整数について `P` を「4 の倍数である」、`Q` を「偶数である」とします。4 の倍数は必ず偶数です。ところが 6 は偶数でも 4 の倍数ではありません。`Q` が成り立つだけでは、十分条件の一つである `P` まで成り立つとはいえません。

### Lean での証明

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  intro h
  apply h False True
  intro hf
  exact True.intro
  exact True.intro
```

</details>

### 紙で考える課題

`P`、`Q`、`P → Q`、`(P → Q) ∧ Q`、`((P → Q) ∧ Q) → P` の5列で、4行の真理値表を作ってください。どの行が後件肯定の反例ですか。前提の一方が偽の行を反例にできない理由も説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

前提をまとめて `A = (P → Q) ∧ Q` と書きます。推論の妥当性は、最後の列の `A → P` がすべての行で真かどうかで調べられます。

| P | Q | P → Q | (P → Q) ∧ Q | ((P → Q) ∧ Q) → P |
| --- | --- | --- | --- | --- |
| 真 | 真 | 真 | 真 | 真 |
| 真 | 偽 | 偽 | 偽 | 真 |
| 偽 | 真 | 真 | 真 | 偽 |
| 偽 | 偽 | 真 | 偽 | 真 |

3行目では、二つの前提 `P → Q` と `Q` がそろって真で、結論の `P` が偽です。これが反例です。前提の一方でも偽なら `A` が偽になり、`A → P` は真になります。その行では推論を反駁できません。

</details>

## 第15問　具体的な証人を与える存在証明

構成的な存在証明では条件を満たす具体的な対象を示します。整数の中から x+1=3 を満たす候補を自分で選び、その候補を検証します。

```lean
example : ∃ x : ℤ, x + 1 = 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 は整数で、2 + 1 = 3 です。この一つの代入例で存在が確かめられます。等式を解いて候補を探す作業と、候補が正しいと確認する作業に分けられます。

### Lean での証明

```lean
example : ∃ x : ℤ, x + 1 = 3 := by
  refine ⟨2, ?_⟩
  norm_num
```

</details>

## 第16問　場合分けによる存在証明の論理構造

第15問では方程式 `x + 1 = 3` を解いて証人を選べました。今回は、命題 `P` が成り立てば `u` が、成り立たなければ `v` が条件 `R` を満たすと分かっています。`P` の真偽を先に決めなくても、存在を証明できるでしょうか。

例えば「正の無理数 `a` と無理数 `b` で、`a^b` が有理数になる組がある」という問題では、`t = (√2)^(√2)` が有理数かどうかで組を選べます。Lean では、この場合分けの論理を証明します。

```lean
example {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
ここでは `P` の判定は与えられていません。`by_cases hp : P` で排中律を使い、`P` の場合には `hu hp` から `R u` を、`¬ P` の場合には `hv hp` から `R v` を得ました。

これで、どちらの場合にも条件を満たすものが存在すると分かります。この議論だけでは、どちらの候補を証人にすればよいかは特定できません。

### Lean での証明

```lean
example {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  by_cases hp : P
  exact ⟨u, hu hp⟩
  exact ⟨v, hv hp⟩
```

</details>

### 紙で考える課題

`t = (√2)^(√2)` とし、`P` を「`t` は有理数である」とします。`P` と `¬ P` の場合にそれぞれどの組 `(a, b)` を選べばよいでしょうか。`(√2, √2)` と `(t, √2)` を使って、`a` と `b` が無理数で `a^b` が有理数になることを確かめてください。実際にどちらの場合かを決める必要はありますか。

<details>
<summary>紙の課題の解答例を開く</summary>

`R` を「組の第1成分は正の無理数で、第2成分も無理数であり、第1成分を第2成分で累乗した値が有理数になる」という条件とします。$\sqrt{2}$ は正の無理数です。$t=(\sqrt{2})^{\sqrt{2}}$ とおきます。

- **$t$ が有理数の場合**は、$u=(\sqrt{2},\sqrt{2})$ を選びます。両成分は無理数で、$a^b=t$ は仮定から有理数です。
- **$t$ が無理数の場合**は、$v=(t,\sqrt{2})$ を選びます。$t$ は正なので、底も指数も条件を満たします。正の底についての指数法則により、$a^b=((\sqrt{2})^{\sqrt{2}})^{\sqrt{2}}=(\sqrt{2})^2=2$ は有理数です。

どちらの場合にも条件を満たす組があります。したがって、存在を証明する段階で $t$ の有理性を判定する必要はありません。Lean の `hu` と `hv` はそれぞれ上の二つの議論に対応します。

**発展**　実際には後者です。$\sqrt{2}$ は $x^2-2=0$ の解である無理数です。底も指数も代数的で、底は 0 でも 1 でもなく、指数は無理数なので、[ゲルフォント–シュナイダーの定理（MathWorld）](https://mathworld.wolfram.com/GelfondsTheorem.html) により $t$ は超越数であり、特に無理数です。この発展事項はゲームの証明には使いません。

</details>

## 第17問　決定可能性が与えられた命題の排中律

第2回第6問と同じ `P ∨ ¬ P` がゴールです。今回は `[Decidable P]` が仮定に加わりました。これは、`P` の証明を持つ場合と `¬ P` の証明を持つ場合のいずれかを、Lean が利用できるという意味です。

`by_cases hp : P` はこの判定を使います。そこで、任意の命題に対する排中律を新たに使わずに、与えられた `P` について選言を証明できます。

```lean
example (P : Prop) [Decidable P] : P ∨ ¬ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
与えられた判定から `P` の証明が得られる場合は選言の左側を、`¬ P` の証明が得られる場合は右側を示します。この二つの場合で尽くせる根拠は、与えられた `[Decidable P]` です。一般の排中律は要りません。

例えば、自然数の等しさは計算で判定できます。一方、古典論理を使うと、具体的な計算法が分からない命題にも形式上 `Decidable` を与えられます。そのため、判定を仮定できることだけでは、実行できる計算法があるとは限りません。

補助教材 `Test/World05Axioms.lean` の `#print axioms TextII.decidableExcludedMiddle` で、この定理の証明が公理に依存しないことを確認できます。第2回第6問に対応する `TextII.excludedMiddle` と比べてみましょう。

### 公理への依存を比べる

[補助教材](../Test/World05Axioms.lean) を Lean で開き、次のコマンドの結果を比べましょう。これはゲームの入力欄の外で行う確認です。

```lean
#print axioms TextII.excludedMiddle
#print axioms TextII.decidableExcludedMiddle
```

第2回第6問に対応する最初の証明は `Classical.choice` を含む公理に依存します。第5回第17問に対応する二つ目の証明は、仮定として受け取った判定を使うので、公理には依存しません。後からこの定理を使う人が、どのように判定を用意するかは別の問題です。

### Lean での証明

```lean
example (P : Prop) [Decidable P] : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp
```

</details>

## 第18問　真理値表で同値を確認する

`TextII.implicationTable p q` は `if p then q else true` と定義されています。第2問の `!p || q` と、任意の `Bool` の入力で一致することを示しましょう。`Bool` は `false` と `true` の二つのコンストラクタを持つため、`cases` で全場合を調べられます。

```lean
example (p q : Bool) : TextII.implicationTable p q = (!p || q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
p と q の真偽には四通りあります。含意が偽になるのは p が真で q が偽の一通りです。「p でない、または q」もこの一通りに限って偽なので、二つの真理値は一致します。

二つの `Bool` に対して四通りをすべて調べました。`decide` で個別の等式を証明しています。これは真理値表の確認であり、次の問題の任意の `Prop` に対する証明とは区別されます。

### Lean での証明

```lean
example (p q : Bool) : TextII.implicationTable p q = (!p || q) := by
  cases p
  cases q
  decide
  decide
  cases q
  decide
  decide
```

</details>

## 第19問　Prop 上の同値を証明する

第18問では `Bool` の四通りの入力で計算結果を比べました。今度は任意の命題 `P`、`Q` について、含意と選言が同値であることを証明します。第4問で練習したのは、この同値のどちらの向きだったでしょうか。

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
順方向では `P → Q` を仮定し、排中律を使って `P` の真偽で分けます。`P` が成り立てば含意から `Q` を得ます。成り立たなければ `¬ P` を得ます。どちらでも `¬ P ∨ Q` が従います。

逆方向は第4問と同じです。`P` を仮定し、与えられた `¬ P ∨ Q` を分けます。左なら矛盾から `Q` を導き、右ならそのまま `Q` を得ます。こちらに排中律は要りません。

`TextII.impAsOr P Q` の一行で両方向を示せるのは、第3回第3問でこの議論を済ませたからです。

### Lean での証明

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  exact TextII.impAsOr P Q
```

</details>

## 第20問　前向き推論で二つの含意をつなぐ

`P` から `R` へ進む途中で、どの命題を示せばよいでしょうか。第10問の前向き推論と第11問の `have` を組み合わせ、途中の結論に名前を付けてみましょう。

```lean
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`P → Q` と `Q → R` が成り立つとし、`P` を仮定します。まず `P → Q` と `P` に前件肯定を使って `Q` を得ます。次に、`Q → R` とこの `Q` にもう一度前件肯定を使って `R` を得ます。前の推論の結論が、次の推論の前提になっています。

### Lean での証明

```lean
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by
  intro hpq hqr hp
  have hq : Q := hpq hp
  exact hqr hq
```

</details>

## 第21問　誤った推論：前件否定の反例

`P → Q` と `¬ P` から `¬ Q` を導く推論を**前件否定**といいます。第13問の後件否定と比べ、どちらの命題を否定して出発するかを確かめましょう。

この推論に対する反例を探します。否定を表す `¬ A` は `A → False` と読めることを思い出してください。

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`P` を偽、`Q` を真とします。`P → Q` と `¬ P` はどちらも真ですが、結論の `¬ Q` は偽です。したがって前件否定は一般には使えません。

例えば、4 の倍数が必ず偶数でも、4 の倍数でない数が奇数とは限りません。6 が反例です。

Lean では `apply h False True` によって、含意と前件の否定を示し、さらに後件の証明を渡すことになります。`¬ False` は `False → False` なので、二つ目の前提は受け取った仮定をそのまま返せば示せます。最後の一手は、得られた `¬ True` に `True.intro` を渡して矛盾を作るためです。

### Lean での証明

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  intro h
  apply h False True
  intro hf
  exact True.intro
  intro hf
  exact hf
  exact True.intro
```

### 第5回のまとめ

#### 推論の向きを確かめる
`P → Q` が分かっているとき、`P` から `Q` を得る前件肯定と、`¬ Q` から `¬ P` を得る後件否定は正しい推論です。`Q` から `P` へ戻る後件肯定と、`¬ P` から `¬ Q` を導く前件否定には、どちらにも反例があります。最初の問いでは、偶数の 6 が 4 の倍数に当たらないことが決め手です。

#### 場合分けの根拠を確かめる
第1・16問の `by_cases`、第5・19問の順方向では排中律を使いました。第4・6・7・13問では、すでにある仮定と否定の定義で進められます。第17問の `by_cases` は与えられた `[Decidable P]` を使うので、一般の排中律は要りません。

#### 計算と証明を読み分ける
`Bool` では四通りの入力について値を計算し、`Prop` では任意の命題について両方向の含意を証明しました。次の第6回「集合と要素」では、元が集合に属するという命題に、ここまでの推論を使います。

</details>

### 紙で考える課題

`P`、`Q`、`P → Q`、`¬ P`、`¬ Q`、`(P → Q) ∧ ¬ P`、`((P → Q) ∧ ¬ P) → ¬ Q` の7列で真理値表を作ってください。第14問の表と比べて反例の行は同じですか。二つの推論で、二番目の前提と結論はどう違いますか。

<details>
<summary>紙の課題の解答例を開く</summary>

前提をまとめて `B = (P → Q) ∧ ¬ P` と書きます。最後の列で `B → ¬ Q` を調べます。

| P | Q | P → Q | ¬ P | ¬ Q | (P → Q) ∧ ¬ P | ((P → Q) ∧ ¬ P) → ¬ Q |
| --- | --- | --- | --- | --- | --- | --- |
| 真 | 真 | 真 | 偽 | 偽 | 偽 | 真 |
| 真 | 偽 | 偽 | 偽 | 真 | 偽 | 真 |
| 偽 | 真 | 真 | 真 | 偽 | 真 | 偽 |
| 偽 | 偽 | 真 | 真 | 真 | 真 | 真 |

第14問と同じ3行目が反例です。`P → Q` は真で、`¬ P` も真ですが、`¬ Q` は偽です。

- 後件肯定では、`Q` を二番目の前提にして `P` を結論にします。
- 前件否定では、`¬ P` を二番目の前提にして `¬ Q` を結論にします。

どちらも、`P` が成り立たなくても別の理由で `Q` が成り立つ可能性を見落としています。

</details>
