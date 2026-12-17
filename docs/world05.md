# 第5回　恒真式と推論

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全21問。推論が必ず正しいかを証明と反例で判定することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World05Axioms.lean)

## 第1問　排中律で示すパースの法則

命題変数にどのような真理値を割り当てても真になる論理式を**恒真式**といいます。今回は、含意が三つ重なったパースの法則 `((P → Q) → P) → P` を扱います。

一番外側の含意に注目しましょう。仮定 `(P → Q) → P` は「`P → Q` を示せば `P` が得られる」と読めます。では、`P` が成り立たない場合、`P → Q` はどうなるでしょうか。第2回第6問の排中律と、第3回第1問の「偽の仮定を持つ含意」を思い出してください。

この問題では `open scoped Classical` をあらかじめ指定しているので、そのまま `by_cases` を使えます。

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

### Lean での証明

ゲームでは古典論理が使えるように設定してあります。通常の Lean で試すときは、下の例のように証明の冒頭に `classical` を書けます。

```lean
example (P Q : Prop) : ((P → Q) → P) → P := by
  classical
  intro h
  by_cases hp : P
  exact hp
  apply h
  intro hpos
  exfalso
  exact hp hpos
```

</details>

<details>
<summary>補足　パースの法則からも排中律を導けるか</summary>

任意の命題についてパースの法則が成り立つと仮定します。排中律を示したい命題を `P` とし、`R` を `P ∨ ¬ P` と置きます。パースの法則に `R` と `False` を入れると、`((R → False) → R) → R` が得られます。そこで `¬ R → R` を示せば十分です。

`¬ R` を仮定します。もし `P` なら、選言の左側から `R` が得られて矛盾します。したがって `¬ P` です。今度は選言の右側から `R` が得られます。これで `¬ R → R` が示せたので、パースの法則から `R`、すなわち `P ∨ ¬ P` が従います。

[補助教材の `TextII.peirce_iff_em`](../Test/World05Axioms.lean) で、二つの原理が互いに導けることを確認できます。

</details>

## 第2問　真理値表を計算する：Bool と decide

`Prop` は証明する命題、`Bool` は計算するデータです。`TextII.implicationBool p q` は `!p || q` と定義されています。四つの入力に対する計算結果を、等式という命題として確認します。`decide` は具体的で決定可能なゴールを計算して証明します。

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

すべての P、Q について P → Q が成立するわけではありません。反例となる真理値の組合せを選び、全称命題を否定します。`True.intro` は命題 `True` の証明です。

```lean
example : ¬ (∀ P Q : Prop, P → Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P に真、Q に偽を入れると、P の証明はあるのに Q は導けません。この一例で、どんな P と Q を選んでも P → Q が成り立つという主張は崩れます。

### Lean での証明

```lean
example : ¬ (∀ P Q : Prop, P → Q) := by
  intro h
  apply h True False
  exact True.intro
```

</details>

## 第4問　含意と選言：構成的な方向

第3ワールドで `(P → Q) ↔ (¬ P ∨ Q)` を証明しました。今回は右から左の方向だけを取り出し、古典論理が不要な理由を考えます。選言の証明が既にあるので `rcases` で場合分けできます。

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

¬ ¬ P は (¬ P) → `False` です。古典論理では P と同値ですが、二方向で使う論理は異なります。順方向では背理法を、逆方向では否定の定義を使います。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example (P : Prop) : (¬ ¬ P) ↔ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
¬¬P のもとで ¬P を仮定すると矛盾するので、古典論理では P を得ます。逆に P からは、仮に ¬P もあれば矛盾すると直接言えます。古典論理を使ったのは前半です。

### Lean での証明

```lean
example (P : Prop) : (¬ ¬ P) ↔ P := by
  classical
  constructor
  intro h
  by_contra hp
  exact h hp
  intro hp hnp
  exact hnp hp
```

</details>

## 第6問　De Morganの法則：連言の否定と古典論理

連言の否定の同値は第2ワールドで証明しました。ここでは構成的な逆方向を取り出します。どちらかの否定が成立しているなら、両方が成立することはあり得ません。

```lean
example (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
この方向は排中律を使わずに証明できます。一般の逆向き（¬(P ∧ Q) から ¬P ∨ ¬Q）には構成的論理にない原理が必要です。第2ワールドの `TextII.deMorganAnd` と比較しましょう。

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

## 第7問　De Morganの法則：選言の否定

第2ワールドの法則を復習します。今回は証明済みの `TextII.deMorganOr` を呼ぶだけでなく、両方向に一般の排中律が不要なことを自分の証明で確かめましょう。

```lean
example (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
選言を否定するには二つの候補を両方とも排除する必要があります。一つでも成り立てば選言を作れるからです。この証明は与えられた選言の分解だけで進みます。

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

同値と連言は違う論理記号ですが、ともに二つの情報を持ちます。同値からは `.mp` と `.mpr`、連言からは `.1` と `.2` を取り出せます。今回は角括弧ではなく山括弧の無名コンストラクタ `⟨ , ⟩` を使い、二つの証明を組み立てます。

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
P が成立すれば Q が従うはずですが、Q は否定されています。したがって P は成り立ちません。これは含意を対偶の向きに使う推論です。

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

P → Q と Q から P を導く後件肯定は、一般には妥当ではありません。例えば n=6 は偶数ですが4の倍数ではありません。真理値 P=偽、Q=真 を代入して形式的に反例を示します。

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P を偽、Q を真とします。含意と Q はともに真ですが、P は偽です。結論が成り立っていても、それを導くのに十分な条件がすべて成立するとは限りません。

### Lean での証明

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  intro h
  have hpq : False → True := fun _ => True.intro
  exact h False True hpq True.intro
```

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

正の無理数 a と無理数 b で a^b が有理数になる組があるという例では、t=(√2)^√2 が有理数か否かで候補を変えます。この問題はその論理構造だけを抽象化しています。P が真なら u、偽なら v が条件 R を満たします。実数乗の定理そのものはここでは形式化しません。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P が真なら u が、P が偽なら v が条件を満たします。どちらの場合にも証人がいるので存在は示せますが、常に同じ証人を選べるとは限りません。

### Lean での証明

```lean
example {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  classical
  by_cases hp : P
  exact ⟨u, hu hp⟩
  exact ⟨v, hv hp⟩
```

</details>

## 第17問　決定可能性が与えられた命題の排中律

`[Decidable P]` は P の決定可能性が型クラスの仮定として与えられていることを意味します。今回は `classical` を使わず、この仮定で場合分けします。決定可能性があることが常に実行可能な計算方法を意味するわけではありません。

```lean
example (P : Prop) [Decidable P] : P ∨ ¬ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
命題 P を判定できるという仮定から、P の証明か P の否定の証明のいずれかを取り出せる。前者なら選言の左を、後者なら右を選んで結論を得る。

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

前問では `Bool` による真理値表を確認しました。ここでは任意の命題 P、Q について同値の証明を与えます。第3ワールドで証明した `TextII.impAsOr P Q` を再利用してみましょう。

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
P → Q を仮定して P の真偽で分けます。P が真なら Q、偽なら ¬P です。逆に ¬P または Q が成り立つとき P を仮定すれば、前者は矛盾し、後者では Q がそのまま従います。

### Lean での証明

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  exact TextII.impAsOr P Q
```

</details>

## 第20問　前件肯定を一行で表す

真理値表では P と P → Q がともに真となる行は P と Q が真の場合だけです。第9・10問と同じ命題を、今回は証明項を直接渡して証明しましょう。

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
P が真であり、さらに P ならば Q であることが分かっています。含意の前提は満たされているので Q を得ます。この推論が前件肯定です。

### Lean での証明

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  exact hpq hp
```

</details>

## 第21問　前件否定の反例

P → Q と ¬P から ¬Q を導く前件否定は一般には誤りです。真理値表で P=偽、Q=真 の行を考えます。前提は両方真ですが結論 ¬Q は偽です。Lean では `¬ False` は `False → False` と定義上同じです。

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
P を偽、Q を真とします。P → Q と ¬P はともに真ですが、¬Q は偽です。前提がすべて真で結論が偽になる例があるので、この推論は一般には使えません。

### Lean での証明

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  intro h
  have hpq : False → True := fun _ => True.intro
  have hnp : ¬ False := fun hf => hf
  exact h False True hpq hnp True.intro
```

</details>
