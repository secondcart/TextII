# 第4回　量化記号

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

「どの人にも相談相手がいる」と「全員に共通の相談相手がいる」は同じ意味でしょうか。

全25問。変数を決める順序に注目して、証人をいつ選べるか、条件を否定すると何が変わるかを考えます。

第9・18・25問では、紙の課題の解答例と Lean の模範解答を別々に開けます。[補助教材](../Test/World04Supplement.lean) では、別の証人を選ぶ方法や、画面の `↑n` と入力時の `n.val` の対応を確認できます。

## 第1問　任意の実数の平方は非負

第1回第10問では、束縛変数の名前を変えても命題の意味が変わらないことを確かめました。今回は、そこで使った平方の非負性そのものを証明します。`intro x` で受け取る実数について、何を仮定してよいでしょうか。

```lean
example : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`intro x` で固定した `x` の符号は分かりません。`sq_nonneg x` はどの実数にも使えるので、これで全称命題が示せます。第21問では、この命題を否定するとどんな文になるかを調べます。

### Lean での証明

```lean
example : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  exact sq_nonneg x
```

</details>

## 第2問　全称命題を特定の元に適用する

`∀ x ∈ A, P x` は `∀ x : α, x ∈ A → P x` の略記です。`Set α` は α の元からなる集合、∈ は所属を表します。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
集合 `A` のすべての元で `P` が成り立ちます。特に `a` を代入すると、`a ∈ A → P a` が得られます。仮定から `a ∈ A` が分かるので、`P a` が成り立ちます。

Lean では `exact h a ha` とも書けます。`h` に元 `a` と、その元が集合に属する証明 `ha` を順に渡しています。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  apply h
  exact ha
```

</details>

## 第3問　平方が9になる実数を選ぶ

第1問では任意の実数を受け取りました。平方が 9 になる実数が存在すると示すときは、誰がその数を選ぶのでしょうか。自分で選んだ値を式に代入して確かめましょう。

```lean
example : ∃ x : ℝ, x ^ 2 = 9 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
3² = 9 が確かめられた時点で存在は証明できています。−3 も解ですが、存在だけが問われるときには解をすべて求める必要はありません。

### Lean での証明

```lean
example : ∃ x : ℝ, x ^ 2 = 9 := by
  refine ⟨3, ?_⟩
  norm_num
```

</details>

## 第4問　存在命題から条件の一部を取り出す

制限付き存在量化は所属条件と性質の連言です。仮定から証人と条件を取り出し、同じ証人を結論に使います。

```lean
example {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮定から、`A` に属し `P` と `Q` の両方を満たす元 `x` を一つ取ります。この `x` について `x ∈ A` と `P x` がすでに分かっています。したがって、同じ `x` を結論の証人に使えます。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  rcases h with ⟨x, hxA, hp, hq⟩
  refine ⟨x, ?_⟩
  exact ⟨hxA, hp⟩
```

</details>

## 第5問　一意存在：2倍すると6になる実数

`∃!` は、条件を満たす対象がただ一つ存在するという意味です。まず候補を選び、実際に条件を満たすことを示します。次に、同じ条件を満たすどの実数も、その候補に等しいことを示します。

```lean
example : ∃! x : ℝ, 2 * x = 6 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
3 を二倍すると 6 なので解は実際にあります。どの解 y も 2y = 6 の両辺を 2 で割れば y = 3 です。存在と一意性は別々の主張です。

### Lean での証明

```lean
example : ∃! x : ℝ, 2 * x = 6 := by
  refine ⟨3, ?_, ?_⟩
  norm_num
  intro y hy
  linarith
```

</details>

## 第6問　制限付き全称量化：正の実数

集合 {x : ℝ | 0 < x} は正の実数全体です。全称量化では集合への所属を仮定し、そのとき条件が成り立つことを示します。

```lean
example : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の実数の集合に入る x は 0 < x を満たすので 0 ≤ x です。制限付き全称命題では、集合の外の元に対してこの結論を要求しません。

### Lean での証明

```lean
example : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  intro x hx
  change 0 < x at hx
  exact le_of_lt hx
```

</details>

## 第7問　制限付き存在量化：正で平方が4

今度は候補が集合に属することも証明します。平方が同じ二つの実数のうち、指定された範囲に入るのはどちらでしょうか。

```lean
example : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 は正で、2² = 4 です。−2 も等式は満たしますが、指定された集合には入りません。範囲を限った存在命題では、証人がその範囲に入ることも必要です。

### Lean での証明

```lean
example : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  refine ⟨2, ?_, ?_⟩
  change 0 < (2 : ℝ)
  norm_num
  norm_num
```

</details>

## 第8問　任意の実数より大きい実数が存在する

第1回第9問では、与えられた実数より大きい実数を一つ選びました。今回は `∀` と `∃` の順序に注目しましょう。`y` を選ぶ時点で、`x` の値はもう与えられているでしょうか。

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が決まった後で y = x+1 と置くと y−x = 1 > 0 です。先に選ばれた x に応じて y を選び直せることが、この量化の順序の意味です。

### Lean での証明

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  intro x
  use x + 1
  linarith
```

</details>

## 第9問　すべての実数より大きい実数は存在しない

第8問の `∀ x` と `∃ y` の順序を入れ替えてみます。今度は一つの `y` を先に選び、どんな `x` に対しても同じ `y` を使う必要があります。ゴールの外側の `¬` に注意しましょう。

```lean
example : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x` に候補 `y` 自身を代入することもできます。すると `y > y` となり、矛盾します。第8問で使えた「`x` を見てから `y` を選ぶ」という方法は、順序を入れ替えると使えません。

### Lean での証明

```lean
example : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  intro h
  rcases h with ⟨y, hy⟩
  have hbad : y > y := hy y
  linarith
```

</details>

### 紙で考える課題

第8問の式と、第9問の外側の `¬` を外した式をそれぞれ日本語で読んでください。`y` を選び直せるのはどちらですか。二つの式と、`¬` を戻した第9問の真偽も答えてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**第8問**は「どの実数 `x` に対しても、それより大きい実数 `y` がある」と読みます。これは真です。例えば `x = 5` なら `y = 6`、`x = 10` なら `y = 11` と選べます。一般に `x` が決まるたびに `y = x + 1` と選び直せます。

**第9問の否定記号の内側**は「ある一つの実数 `y` が、すべての実数 `x` より大きい」です。今度は `y` を先に固定するので、後から `x = y` と指定されても選び直せません。`y > y` は成立しないので、この存在命題は偽です。

**第9問全体**は「すべての実数より大きい実数は存在しない」となり、真です。量化記号の順序を替える操作と、式全体を否定する操作を分けて読みます。

</details>

## 第10問　全称量化どうしの交換

対象の範囲が互いに依存しない場合、同じ種類の量化記号は交換できます。P の引数順は変えません。

```lean
example {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x と y の範囲はそれぞれ独立に決まっています。どちらから固定しても調べる組 (x,y) は同じです。量化の順序を替えても、P の第一引数は x のままです。

### Lean での証明

```lean
example {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  constructor
  intro h y x
  exact h x y
  intro h x y
  exact h y x
```

</details>

## 第11問　存在量化どうしの交換

第10問では二つの全称量化の順番を入れ替えました。二つの存在量化でも同じことができるでしょうか。証人を取り出す順番と、条件 `P x y` に渡す引数の順番を区別しましょう。

```lean
example {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
条件を満たす x と y があれば、最初に y を示してから x を示しても、同じ組に関する P x y が成り立ちます。逆向きも証人の提示順を入れ替えるだけです。

### Lean での証明

```lean
example {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  constructor
  intro h
  rcases h with ⟨x, y, hp⟩
  exact ⟨y, x, hp⟩
  intro h
  rcases h with ⟨y, x, hp⟩
  exact ⟨x, y, hp⟩
```

</details>

## 第12問　全称量化の否定：反例が存在する

全称の否定を、集合 `A` の中に反例があるという形に直します。「全員が合格したわけではない」と聞いたとき、少なくとも一人について何が分かるでしょうか。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`A` のすべての元が `P` を満たすわけではないとします。仮に反例がないとしましょう。任意の `x ∈ A` について、もし `¬ P x` なら `x` 自身が反例になります。したがって `P x` です。これではすべての元が `P` を満たし、最初の仮定に反します。よって反例が存在します。

この順方向では、反例の存在を示すときと `P x` を示すときに、排中律に基づく古典論理の背理法 `by_contra` を計2回使いました。

逆方向では、反例を一つ取り、全称命題をその元に適用すれば矛盾します。こちらに排中律は要りません。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x hx
  by_contra hpx
  exact hnone ⟨x, hx, hpx⟩
  intro h hall
  rcases h with ⟨x, hx, hpx⟩
  exact hpx (hall x hx)
```

</details>

## 第13問　存在量化の否定：どの元も満たさない

存在の否定を考えます。「合格した人が一人もいない」と「どの人も合格していない」を両方向に読み替えましょう。集合 `A` の元を一つ固定すると、何を示せばよいでしょうか。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`A` に `P` を満たす元が存在しないとします。任意の `x ∈ A` について、もし `P x` なら `x` が証人になり、仮定に反します。よって `¬ P x` です。

逆に、どの `x ∈ A` についても `¬ P x` が成り立つとします。`P` を満たす元が存在すれば、その証人にこの全称命題を適用して矛盾します。どちらの向きも、否定したい命題を仮定して矛盾を示すだけで、排中律は使いません。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  constructor
  intro h x hx hp
  exact h ⟨x, hx, hp⟩
  intro h hex
  rcases hex with ⟨x, hx, hp⟩
  exact h x hx hp
```

</details>

## 第14問　空集合についての全称命題

空集合には元がありません。空集合に属するという仮定から矛盾が導けるため、条件 P の内容にかかわらず全称命題は真です。

```lean
example {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の `x` について、`x ∈ ∅` と仮定します。空集合には元がないので、この仮定だけで矛盾します。矛盾からはどんな命題も導けるので、`P x` が従います。したがって空集合についての全称命題は真です。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  intro x hx
  exfalso
  change False at hx
  exact hx
```

</details>

## 第15問　空集合についての存在命題

第14問では、空集合のすべての元が条件 P を満たすと示せました。では、P を満たす元が空集合に一つでもあると言えるでしょうか。条件 P の内容と、元が所属する範囲を分けて考えます。

```lean
example {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
条件を満たす元が存在すると仮定します。その証人 `x` は空集合に属するはずですが、空集合には元がありません。`P x` の内容を調べるまでもなく、所属条件だけで矛盾します。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  intro h
  rcases h with ⟨x, hx, hp⟩
  change False at hx
  exact hx
```

</details>

## 第16問　多重量化の否定

変数の順番と範囲を保ち、外側の量化記号から順に否定を内側へ移します。まず第12問の定理を使い、次に第13問の定理を使いましょう。

```lean
example {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`A` のすべての元に `B` の中で相手が見つかることを否定すると、相手の見つからない `x ∈ A` が一つあります。その `x` では、どの `y ∈ B` も条件を満たしません。

最初の `rw [TextII.notBForall]` の後、書き換えたい `¬ (∃ y ∈ B, P x y)` は `∃ x` の内側にあり、そこで束縛された `x` に依存します。通常の `rw` はこの位置に届きません。`simp only [TextII.notBExists]` なら、量化記号の内側に入って指定した定理で書き換えられます。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  rw [TextII.notBForall]
  simp only [TextII.notBExists]
```

</details>

## 第17問　任意の実数には和を0にする相手がある

与えられた実数に応じて、和を 0 にする相手を選びましょう。次の問題では、この主張を否定した文の真偽を調べます。

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が決まったら y = −x を選べます。実際に x + (−x) = 0 です。足して 0 にする相手は最初の数によって変わります。

### Lean での証明

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  intro x
  refine ⟨-x, ?_⟩
  ring
```

</details>

## 第18問　否定文を作ることと真偽の判定

第17問の主張を否定して得られる文は、このゴールのいちばん外側の `¬` を外した部分です。正しく否定文を作ることと、その文が真かどうかを判定することを分けて考えましょう。

```lean
example : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
仮定から取り出した `x` に対しても、第17問で選んだ `-x` を足せます。和は 0 になるので、仮定と矛盾します。ここで矛盾したのは、いちばん外側の `¬` の内側にある存在命題です。

### Lean での証明

```lean
example : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  intro h
  rcases h with ⟨x, hx⟩
  apply hx (-x)
  ring
```

</details>

### 紙で考える課題

第17問の主張を否定した文を、文末に「わけではない」を付けずに日本語で書いてください。元の主張とその否定のどちらが真ですか。第18問のゴール全体はどちらの真偽をどう述べていますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**元の主張**は「どの実数にも、足すと和が 0 になる実数がある」です。与えられた `x` に対して `-x` を選べるので、真です。

**その否定**は「ある実数があって、それにどんな実数を足しても和は 0 にならない」です。「どの実数にも」を「ある実数があって」に、「相手がある」を「どの相手でも」に替え、最後に等式を否定しました。どの候補にも和を 0 にする相手がいるため、この否定文は偽です。

**第18問全体**は、この否定文が偽だと述べています。いちばん外側にもう一つ `¬` があるので、第18問のゴール全体は真です。

</details>

## 第19問　型全体での全称量化の否定

型 `α` のすべての元を含む集合を全体集合といい、Lean では `Set.univ : Set α` と書きます。どの `x : α` もこの集合に属するので、範囲を `Set.univ` に限っても対象は変わりません。

第12問の定理を全体集合に適用し、その結果に `h` と名前を付けましょう。`rw [補題] at h` で、`h` の中から所属条件を一つずつ取り除けます。

```lean
example {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第12問で `A` を全体集合とします。すべての元がこの集合に属するので、左辺の「集合のどの元でも」は「型のどの元でも」と同じです。右辺の反例にも、集合への所属という制約は残りません。これで型全体についての同値が得られます。

全称の否定から反例を得る順方向では、第12問の証明を通じて排中律を使っています。逆方向は反例に全称命題を適用するだけなので、排中律は要りません。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  have h := TextII.notBForall Set.univ P
  rw [Set.forall_mem_univ] at h
  rw [Set.exists_mem_univ] at h
  exact h
```

</details>

## 第20問　型全体での存在量化の否定

今度はゴールを書き換え、第13問の定理を使える形にします。`rw [← 補題]` で、型全体を動く変数に「全体集合に属する」という条件を付けてみましょう。

```lean
example {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`P` を満たす元が型全体に存在しないことは、全体集合にそのような元が存在しないことと同じです。第13問により、これは全体集合のすべての元で `¬ P x` が成り立つことと同値です。すべての元が全体集合に属するので、`∀ x, ¬ P x` と読めます。

第13問と同じく、存在の否定を扱うこの同値にはどちらの向きにも排中律は要りません。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  rw [← Set.exists_mem_univ]
  rw [← Set.forall_mem_univ]
  exact TextII.notBExists Set.univ P
```

</details>

## 第21問　実数の平方の命題を否定する

第1問の「すべての実数の平方は 0 以上」を否定すると、どんな実数が存在するという文になるでしょうか。第19問の否定法則で言い換えてから、実際にそのような実数があるかを第1問の結果で判断してみましょう。

```lean
example : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
「すべての x で 0 ≤ x²」の否定は「ある x で 0 ≤ x² が成り立たない」です。実数の順序により後者の条件は x² < 0 と同値です。ここで示したのは二つの文の同値で、実際には両方とも偽です。

### Lean での証明

```lean
example : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  rw [TextII.notAll]
  simp only [not_le]
```

</details>

## 第22問　正の自然数に最大元があるという主張の否定

Lean の自然数 `ℕ` は 0 を含みます。ここでは 1, 2, 3, … を扱うため、値とその値が正である証明を組にした型 `TextII.PosNat` を使います。

`n : TextII.PosNat` から自然数の値を取り出す `n.val` は、画面では `↑n` と表示されます。例えば、画面の `↑m ≤ ↑n` は `m.val ≤ n.val` と入力できます。

「最大元がある」を否定すると、どの候補について何を示せばよいでしょうか。

```lean
example : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
最大元があるとは、ある正の自然数 `n` に対し、すべての正の自然数 `m` が `m ≤ n` を満たすことです。これを否定すると、どの `n` に対しても `m ≤ n` を満たさない `m` が存在します。つまり `m > n` です。`m` は `n` に応じて選べます。

### Lean での証明

```lean
example : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  rw [TextII.notExists]
  simp only [TextII.notAll, not_le]
```

</details>

## 第23問　正の自然数には最大元がない

第22問の右辺を実際に証明しましょう。画面の `↑m > ↑n` は、正の自然数の値どうしの比較 `m.val > n.val` です。

証人 `m` を作るには、自然数の値と、それが正である証明が必要です。さらに、その値がもとの数より大きいことを示しましょう。

```lean
example : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数 `n` の次の数も正で、`n` より大きいので、`n` は最大元になれません。

`⟨n.val + 1, hm⟩` の値は `n.val + 1` です。そこで `change n.val + 1 > n.val` と書くと、組から値を取り出した後の不等式をそのまま扱えます。

### Lean での証明

```lean
example : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  intro n
  have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val
  refine ⟨⟨n.val + 1, hm⟩, ?_⟩
  change n.val + 1 > n.val
  omega
```

</details>

## 第24問　否定の自動変形：push Not

量化の否定法則を理解した後で、自動化を試します。Mathlibの新しい記法 `push Not` を使い、仮定の否定を内側へ移します。

```lean
example {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自動化は変形を実行する手段です。なぜその変形が正しいかは第19問で確認済みです。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  push Not at h
  exact h
```

</details>

## 第25問　実数列の収束条件を否定する

実数列 `a` が `L` に収束するとは、どんな正の許容誤差 `ε` に対しても、ある番号 `N` 以降のすべての項が `|a n - L| < ε` を満たすことです。添字は正の自然数で、`↑n ≥ ↑N` は `N` 番目自身も含みます。

この条件を外側から順に否定しましょう。`0 < ε` と `n.val ≥ N.val` はどちらも含意の前提です。第3回で学んだ `TextII.negImp` をどこで使えるでしょうか。

```lean
example (a : TextII.PosNat → ℝ) (L : ℝ) :
    (¬ (∀ ε : ℝ, 0 < ε → ∃ N : TextII.PosNat,
      ∀ n : TextII.PosNat, n.val ≥ N.val → |a n - L| < ε)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - L| ≥ ε) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
収束条件を否定すると、ある正の `ε` について、条件を満たす開始番号 `N` が一つもありません。したがって、どの `N` に対しても `n ≥ N` で誤差が `ε` 以上になる項があります。

逆に、このような `ε` があるのに `L` に収束すると仮定します。同じ `ε` に対して収束が保証する `N` を取り、その `N` に対する反例の番号 `n` を選びます。同じ項の誤差が `ε` 未満かつ `ε` 以上になり、矛盾します。

### Lean での証明

```lean
example (a : TextII.PosNat → ℝ) (L : ℝ) :
    (¬ (∀ ε : ℝ, 0 < ε → ∃ N : TextII.PosNat,
      ∀ n : TextII.PosNat, n.val ≥ N.val → |a n - L| < ε)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - L| ≥ ε) := by
  constructor
  intro h
  rcases (TextII.notAll _).mp h with ⟨ε, hε⟩
  rcases (TextII.negImp _ _).mp hε with ⟨hpos, hN⟩
  refine ⟨ε, hpos, ?_⟩
  intro N
  have hn := (TextII.notExists _).mp hN N
  rcases (TextII.notAll _).mp hn with ⟨n, hn'⟩
  rcases (TextII.negImp _ _).mp hn' with ⟨hge, hbad⟩
  exact ⟨n, hge, (not_lt).mp hbad⟩
  intro h hconv
  rcases h with ⟨ε, hpos, hfail⟩
  rcases hconv ε hpos with ⟨N, hN⟩
  rcases hfail N with ⟨n, hge, hbad⟩
  exact (not_lt.mpr hbad) (hN n hge)
```

### 第4回のまとめ

#### 誰を先に決めるか

一人ずつ別の相談相手を選べても、全員に共通の相談相手がいるとは限りません。第8・9問でも、`∀ x : ℝ, ∃ y : ℝ, y > x` では x に応じて y を選べますが、`∃ y : ℝ, ∀ x : ℝ, y > x` では一つの y がすべての実数 x より大きくなければなりません。

#### 否定を外側から読む

変数の順序と範囲を保ち、外側から `∀` と `∃` を入れ替えて、最後に条件を否定します。第25問で収束を否定すると、ある正の誤差 ε に対して、どの開始番号 N を選んでも、`n ≥ N` で誤差が ε 以上の項が見つかります。

#### 排中律を使う向き

第12問で「すべてが満たすわけではない」から反例の存在を導くときは、`by_contra` を二度使いました。第19問の型全体での法則も、この向きで排中律を使います。反例から全称命題を否定する向きと、第13・20問の存在命題の否定は、排中律を使わずに示せます。

次の第5回「恒真式と推論」では、推論が成り立たないことを示す反例を真理値表から探します。

</details>

### 紙で考える課題

「数列 `a` が `L` に収束しない」を、`ε`、`N`、`n` を使い、量化記号を使わずに日本語で書いてください。`N` を変えても固定するものは何ですか。`n = N` の項や、誤差がちょうど `ε` の項も反例に使えますか。

<details>
<summary>紙の課題の解答例を開く</summary>

ある正の実数 `ε` があって、どんな正の整数 `N` を選んでも、`N` 以上の整数 `n` で、第 `n` 項と `L` の距離が `ε` 以上になるものがあります。

`ε` は最初に一つ固定し、`N` を変えても同じ値を使います。反例の番号 `n` は `N` に応じて選び直せます。例えば、ある番号で誤差が大きくても、それより後を開始番号に選ぶと、その項はもう反例には使えません。

`n = N` でも構いません。収束の条件は開始番号の項から適用されるからです。また、誤差がちょうど `ε` の場合も「`ε` 未満」に反するので、反例に使えます。例えば、すべての項が 1 の数列に対し、`L = 0`、`ε = 1` とすれば、どの `N` に対しても `n = N` が反例になり、誤差はちょうど 1 です。

示しているのは指定した `L` への収束の否定です。別の値への収束はあり得ます。

</details>
