# 第11回　同値関係と商集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全33問。同値類の一致を証明し、分割と商集合の関係を説明することが目標です。各問の解答は必要なときだけ開いてください。第3・16・25・30問の紙の課題は、模範解答と解答例を別々に開けます。

[通常の Lean で試す補助教材](../Test/World11Supplement.lean) には、等式の変形を追う別解や、紙の課題と商型の表示を確認できる例があります。

## 第1問　三つの性質から同値関係へ

第10回の最後に、差が偶数となる関係の反射性・対称性・推移性を示しました。この三つを備えた関係を**同値関係**といいます。Lean では `Equivalence R` と書き、`constructor` で三つの性質に分けます。

対称性のゴールは `∀ {x y : ℤ}, TextII.evenDiff x y → TextII.evenDiff y x` です。波括弧の中は、定理を使うときに Lean が関係の証明から推論できる引数です。証明するときは `intro a b hab` で二つの整数と仮定を受け取れます。推移性では、いくつの整数と仮定を受け取るでしょうか。

```lean
example : Equivalence TextII.evenDiff := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
自分自身との差は 0 です。差が 2k なら逆向きの差は 2(−k) で、二つの差が 2k と 2l なら両端の差は 2(k+l) です。したがって反射性・対称性・推移性がそろい、差が偶数となる関係は同値関係です。

### Lean での証明

```lean
example : Equivalence TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  intro a b hab
  exact TextII.evenDiffSymm a b hab
  intro a b c hab hbc
  exact TextII.evenDiffTrans a b c hab hbc
```

</details>

## 第2問　3を法とする合同：成立

`TextII.modRel d m n` は、差 `m - n` が d の整数倍になるという関係です。これを「m と n は d を法として合同」と読みます。1 と 4 をこの順に比べ、差を 3 の整数倍で表しましょう。

```lean
example : TextII.modRel 3 1 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1−4 は −3 で、3×(−1) と書けます。したがって 1 と 4 は 3 を法として合同です。倍数を表す整数には負の数も使えます。

### Lean での証明

```lean
example : TextII.modRel 3 1 4 := by
  unfold TextII.modRel
  refine ⟨-1, ?_⟩
  norm_num
```

</details>

## 第3問　3を法とする合同：不成立

今度は 1 と 2 を比べます。合同であるという仮定から「ある整数が存在する」と言えたら、その整数が満たす等式を調べましょう。

```lean
example : ¬ TextII.modRel 3 1 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
合同なら整数 k があって −1 = 3k です。ところが 3k は 3 で割り切れ、−1 は割り切れません。この矛盾により 1 と 2 は 3 を法として合同ではありません。

### Lean での証明

```lean
example : ¬ TextII.modRel 3 1 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega
```

</details>

### 紙で考える課題

0 から 8 までの九つの整数を、法 3 で合同なものどうしに分けてください。各グループの元をすべて書き、異なるグループに属する二数が合同にならない理由を説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

3 で割った余りが同じものをまとめます。

| 余り | 0 から 8 までで同じ類に入る整数 |
| --- | --- |
| 0 | `{0, 3, 6}` |
| 1 | `{1, 4, 7}` |
| 2 | `{2, 5, 8}` |

二数を `3q + r` と `3p + s` と書くと、差は `3(q - p) + (r - s)` です。余りが同じなら差は 3 の倍数です。余りが異なれば `r - s` は ±1 または ±2 なので、差は 3 の倍数になりません。

ここでは各類のうち指定された範囲の元だけを書きました。整数全体で考えると、例えば余り 1 の類には −2 や 10 も入ります。

</details>

## 第4問　任意の法についての反射性

第10回の「差が偶数となる関係」は、法 2 の合同関係 `TextII.modRel 2` です。ここからは法 d を任意の整数に広げます。どの d でも使えるように、割り算をせずに自分自身との合同を示しましょう。

```lean
example (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の m に対して m−m = 0 = d×0 です。証人を 0 に選べるので反射性が成り立ちます。割り算をしていないため d = 0 でも成立します。

### Lean での証明

```lean
example (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  intro m
  unfold TextII.modRel
  refine ⟨0, ?_⟩
  ring
```

</details>

## 第5問　任意の法についての対称性

二つの整数を入れ替えると、差はどう変わるでしょうか。元の合同から倍率 k と等式を取り出し、逆向きの合同を考えます。

第10回では倍率に掛ける数が定数 2 でした。ここでは `d * k` のように変数どうしの積を扱うので、最後の等式の確認に `nlinarith` を使います。`only [hk]` は、使う仮定を等式 hk に絞る指定です。

```lean
example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
m − n = dk とします。両辺の符号を反転すれば n − m = d(−k) です。−k も整数なので、同じ法で n と m は合同です。`nlinarith only [hk]` は、選んだ証人でこの等式が成り立つことを確かめています。

### Lean での証明

```lean
example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  intro m n hmn
  rcases hmn with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨-k, ?_⟩
  nlinarith only [hk]
```

</details>

## 第6問　任意の法についての推移性

m と n、n と p がそれぞれ法 d で合同だとします。二つの差をどう組み合わせれば、中間の n が消えるでしょうか。最後に二つの等式を使うときは、第5問の `nlinarith only` に続く角括弧に、両方の仮定を並べます。

```lean
example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
m − n = dk、n − p = dl となる整数 k, l を取ります。二つの等式を足すと中間の n が消え、m − p = dk + dl = d(k + l) です。`nlinarith only [hk, hl]` で使った二つの等式は、この計算の出発点です。

### Lean での証明

```lean
example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  intro m n p hmn hnp
  rcases hmn with ⟨k, hk⟩
  rcases hnp with ⟨l, hl⟩
  unfold TextII.modRel
  refine ⟨k + l, ?_⟩
  nlinarith only [hk, hl]
```

</details>

## 第7問　合同関係は同値関係

第4〜6問の結果を `Equivalence` にまとめます。第1問と同じく、対称性と推移性では `∀ {x y : ℤ}, …` のように波括弧で表示された変数も `intro` で受け取れます。

```lean
example (d : ℤ) : Equivalence (TextII.modRel d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
自分自身との差には 0、向きを変えた差には −k、二つをつないだ差には k+l が使えます。この三つの事実がそろったので、固定した d に対する合同は同値関係です。

### Lean での証明

```lean
example (d : ℤ) : Equivalence (TextII.modRel d) := by
  constructor
  exact TextII.modRelRefl d
  intro m n hmn
  exact TextII.modRelSymm d m n hmn
  intro m n p hmn hnp
  exact TextII.modRelTrans d m n p hmn hnp
```

</details>

## 第8問　同値類への所属の定義

代表元 a を固定すると、a と同値な元を一つの集合にまとめられます。`TextII.eqClass R a` の所属条件では、x と a のどちらが関係 R の最初の引数でしょうか。

```lean
example {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
定義によって x が a の類に属することと R x a は同じ条件です。この読み替え自体には反射性さえ要りません。次問から使う `TextII.mem_eqClass` がこの読み替えです。

### Lean での証明

```lean
example {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  rfl
```

</details>

## 第9問　代表元自身は同値類に属する

a は自分の同値類に入るでしょうか。`h : Equivalence R` の三つの性質は `h.refl`、`h.symm`、`h.trans` で取り出せます。所属を関係に戻すと、どれを使うかが分かります。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a が自分の類に属するための条件は `R a a` です。これは R の反射性から従います。したがってどの同値類も、少なくとも代表元を含みます。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  simp only [TextII.mem_eqClass]
  exact h.refl a
```

</details>

## 第10問　共通の元を持つ同値類は一致

二つの類に共通の元 x があるとします。まず a と b を x 経由で結び、次に任意の y の所属を比べます。`h.symm hxa` は関係の向きを逆にし、`h.trans hax hxb` は二つの関係をつなぎます。どちらも途中の元を Lean が推論します。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`R x a` と `R x b` のうち前者の向きを逆にし、推移性を使うと `R a b` が従います。任意の y について `R y a` なら `R y b` です。逆向きも `R b a` を使えば同様です。したがって二つの類は一致します。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  rcases hc with ⟨x, hxa, hxb⟩
  simp only [TextII.mem_eqClass] at hxa
  simp only [TextII.mem_eqClass] at hxb
  have hax : R a x := h.symm hxa
  have hab : R a b := h.trans hax hxb
  ext y
  simp only [TextII.mem_eqClass]
  constructor
  intro hya
  exact h.trans hya hab
  intro hyb
  exact h.trans hyb (h.symm hab)
```

</details>

## 第11問　同値性と同値類の等号

代表元 a, b が同値であることと、二つの同値類が集合として等しいことを結びます。順方向では共通の元を一つ、逆方向では移し替える所属を一つ探します。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`R a b` なら反射性により a は両方の類に属し、共通の元をもつ二つの類は一致します。逆に二つの類が等しければ、自分の類に属する a は b の類にも属します。これは `R a b` です。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  constructor
  intro hab
  apply TextII.classEqOfCommon h a b
  refine ⟨a, ?_, ?_⟩
  exact h.refl a
  exact hab
  intro heq
  have ha : a ∈ TextII.eqClass R a := h.refl a
  rw [heq] at ha
  exact ha
```

</details>

## 第12問　合同な整数の同値類は等しい

3 の倍数全体を、代表元 3 で書いても 0 で書いても同じ集合になることを示します。第11問の `TextII.classEqIff` を使うと、どの二つの整数の合同を示せばよいでしょうか。

```lean
example : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3−0 = 3×1 より、3 と 0 は 3 を法として合同です。同値な二つの代表元は同じ同値類を定めるので、代表元を 3 から 0 に替えても集合は変わりません。

### Lean での証明

```lean
example : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp
  refine ⟨1, ?_⟩
  norm_num
```

</details>

## 第13問　分割：各同値類は空でない

型全体を、空でなく互いに重ならない部分集合に分けたものを**分割**といい、各部分集合を**ブロック**と呼びます。第16問に向けて、同値類全体 `TextII.classes R` が分割になることを三段階で調べます。まず、一つの同値類 S に元があることを確かめます。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
S が同値類全体に属するという定義から、S を a の類と書けます。反射性から a はその類に属します。したがって S の元が少なくとも一つ存在します。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  rcases hS with ⟨a, heq⟩
  subst S
  exact ⟨a, h.refl a⟩
```

</details>

## 第14問　分割：交わるブロックは一致する

二つのブロック S と T が交わるとき、それらが一致すると示せば、異なるブロックには共通の元がないことが分かります。第10問で使った「共通の元」を、今回はどこから得られますか。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
S, T をそれぞれ a, b の同値類と書きます。仮定から x が両方の類に属するので、共通の元をもつ同値類の一致を適用すれば S = T を得ます。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  rcases hS with ⟨a, ha⟩
  subst S
  rcases hT with ⟨b, hb⟩
  subst T
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩
```

</details>

## 第15問　分割：同値類で全体を覆う

任意の x がどれかのブロックに入ることを示します。候補の集合を選ぶと、同値類の一つであることと x を含むことの二つが残ります。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x 自身を代表元とする同値類を選びます。これは定義から同値類全体に属し、反射性から x を含みます。どの x でも同じ選び方ができるので全体を覆います。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  exact ⟨x, rfl⟩
  exact h.refl x
```

</details>

## 第16問　同値関係から分割を作る

`TextII.IsPartition P` は、各ブロックが空でないこと、共通の元を持つ二つのブロックは一致すること、型の全体を覆うことの三条件をこの順に並べた連言です。前の三問をそれぞれどこで使いますか。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各同値類は代表元を含みます。二つの類が交われば対称性と推移性で一致します。また任意の元は自分の類に属します。したがって同値類全体は分割の三条件を満たします。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  unfold TextII.IsPartition
  constructor
  intro S hS
  exact TextII.classNonempty h S hS
  constructor
  intro S hS T hT x hxS hxT
  exact TextII.classOverlap h S T hS hT x hxS hxT
  intro x
  exact TextII.classCover h x
```

</details>

### 紙で考える課題

台集合を `{1, 2, 3, 4}` として、その分割を一つ作り、三条件を確かめましょう。「同じブロックに属する」という関係を満たすすべての順序対を列挙してください。各ブロックの大きさから組の総数も確認しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

例えば `{1, 4}` と `{2, 3}` の二つに分けます。どちらも空でなく、異なるブロックには共通の元がなく、合わせると台集合の四つの元をすべて覆います。よって分割の三条件を満たします。

| ブロック | 同じブロックに入る順序対 |
| --- | --- |
| `{1, 4}` | `(1, 1)`、`(1, 4)`、`(4, 1)`、`(4, 4)` |
| `{2, 3}` | `(2, 2)`、`(2, 3)`、`(3, 2)`、`(3, 3)` |

各ブロックの中で第一成分と第二成分を独立に選びます。同じ元を二度使う組も含めて `2² + 2² = 8` 組です。異なるブロックから一つずつ取った組は含みません。

ほかの分け方でも構いません。例えば大きさ 1 と 3 のブロックなら `1² + 3² = 10` 組になります。

</details>

## 第17問　分割から作る関係：反射性

分割 P から二項関係を作ります。`TextII.sameBlock P a b` は a と b の両方を含むブロックがあるという意味です。`hP : TextII.IsPartition P` の三条件は `hP.1`、`hP.2.1`、`hP.2.2` で順に取り出せます。a を含むブロックを探すにはどの条件が必要ですか。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
分割が全体を覆うので a を含むブロック S を取れます。a が S に属するという同じ事実を二回使えば、a と自分自身が同じブロックに入ることが分かります。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  intro a
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  exact ⟨S, hS, ha, ha⟩
```

</details>

## 第18問　分割から作る関係：対称性

共通のブロックを一つ取ってみましょう。a と b を入れ替えるとき、ブロック自体を選び直す必要があるか考えます。

```lean
example {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a と b が同じブロック S に入るなら、b と a も S に入ります。二つの所属を提示する順を入れ替えるだけです。この議論は任意の集合族で成り立ちます。

### Lean での証明

```lean
example {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  intro a b hab
  rcases hab with ⟨S, hS, ha, hb⟩
  exact ⟨S, hS, hb, ha⟩
```

</details>

## 第19問　分割から作る関係：推移性

a と b を含む S、b と c を含む T は、最初から同じ名前ではありません。分割であることをどこで使うかが鍵です。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
b は S と T の共通の元なので、分割の条件から S = T です。したがって c も S に属します。a と c の共通のブロックとして S を選ぶことができ、推移性が従います。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  intro a b c hab hbc
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hbc with ⟨T, hT, hbT, hc⟩
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  rw [← hST] at hc
  exact ⟨S, hS, ha, hc⟩
```

</details>

## 第20問　分割から同値関係を作る

第17〜19問で示した三つの性質をまとめます。`intro` で元と仮定を受け取ったら、使いたい定理には分割の証明 `hP` が必要か、集合族 P だけでよいかを確かめましょう。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全体を覆うので反射性が成り立ち、二つの所属の交換で対称性が成り立ちます。さらに中間の元を共有する二ブロックは一致するので推移性も成り立ち、同値関係を得ます。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  constructor
  exact TextII.sameBlockRefl hP
  intro a b hab
  exact TextII.sameBlockSymm P a b hab
  intro a b c hab hbc
  exact TextII.sameBlockTrans hP a b c hab hbc
```

</details>

## 第21問　同値関係を一往復して復元する

関係 R から同値類全体を作り、そこから関係を作り直します。同じ類に入ることと `R a b` が同値だと示せば、情報を失っていないと言えます。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
共通の類の代表元を c とすれば `R a c` と `R b c` です。後者を反転してつなぐと `R a b` です。逆に `R a b` なら a と b はともに b の類に入ります。よって元の関係を復元できます。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  constructor
  intro hab
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hS with ⟨c, heq⟩
  subst S
  simp only [TextII.mem_eqClass] at ha
  simp only [TextII.mem_eqClass] at hb
  exact h.trans ha (h.symm hb)
  intro hab
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩
```

</details>

## 第22問　分割の復元：ブロックと同値類の一致

分割の一つのブロック S とその元 a を固定します。新しい関係での a の同値類に入る x と、S の元 x を比べてください。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a と x を含むブロック T があれば、T と S は a を共有するので一致し、x は S に属します。逆に x が S に属すれば S 自身が a と x の共通ブロックです。よって二つの集合は一致します。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  ext x
  simp only [TextII.mem_eqClass]
  constructor
  intro hx
  rcases hx with ⟨T, hT, hxT, haT⟩
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  rw [← hTS]
  exact hxT
  intro hx
  exact ⟨S, hS, hx, ha⟩
```

</details>

## 第23問　分割を一往復して復元する

分割 P から関係を作り、その同値類を集めると元の P に戻るでしょうか。集合族を外延性で比べるとき、任意に取る S の型は `Set α` です。どの元を代表元にできるかは分割の条件から考えましょう。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
新しい同値類の代表元 a は P のあるブロックに入り、第22問の `TextII.blockClassEq` により、その類はこのブロックに一致します。逆に P の各ブロックは空でないので代表元を選べます。その元の類が元のブロックです。よって集合族は一致します。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  ext S
  constructor
  intro hS
  rcases hS with ⟨a, heq⟩
  subst S
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  rw [TextII.blockClassEq hP T hT a ha]
  exact hT
  intro hS
  rcases hP.1 S hS with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [TextII.blockClassEq hP S hS a ha]
```

</details>

## 第24問　商型：同値な代表元から作った商の元は等しい

整数上の法 3 の合同関係と、それが同値関係である証明を `TextII.modSetoid 3` にまとめます。これを使って、互いに合同な整数を一つの元として扱う商型 `TextII.ModThree` を作ります。

`TextII.q3 a` は整数 a から商の元を作ります。`unfold TextII.q3` の後、`Quotient.mk _ a` は画面では `⟦a⟧` と表示されます。`⟦1⟧ = ⟦4⟧` は、1 と 4 が同じ商の元を表すという意味です。

`apply Quotient.sound` の後の `1 ≈ 4` は、この `Setoid` が定める関係です。ここでは `TextII.modRel 3 1 4` を意味します。第2問の合同の証明を思い出しましょう。

```lean
example : TextII.q3 1 = TextII.q3 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1 − 4 = 3 × (−1) なので 1 と 4 は法 3 で合同です。整数としては `1 ≠ 4` ですが、商型では `⟦1⟧ = ⟦4⟧` です。代表元を取り替えても同じ商の元を表せます。

### Lean での証明

```lean
example : TextII.q3 1 = TextII.q3 4 := by
  unfold TextII.q3
  apply Quotient.sound
  change TextII.modRel 3 1 4
  refine ⟨-1, ?_⟩
  norm_num
```

</details>

## 第25問　商型：同値でない代表元から作った商の元は異なる

第24問とは逆向きに、`Quotient.exact` で商の元の等号から代表元の関係を取り出します。仮定に現れる `⟦1⟧ = ⟦2⟧` が真なら、`1 ≈ 2`、つまり `TextII.modRel 3 1 2` が成り立つはずです。第3問と比べてください。

```lean
example : TextII.q3 1 ≠ TextII.q3 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
もし `⟦1⟧ = ⟦2⟧` なら、`Quotient.exact` によって `1 ≈ 2` が従います。ところが 1 − 2 = −1 は 3 の整数倍ではありません。したがって二つの商の元は異なります。

### Lean での証明

```lean
example : TextII.q3 1 ≠ TextII.q3 2 := by
  intro h
  unfold TextII.q3 at h
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  rcases hr with ⟨k, hk⟩
  omega
```

</details>

### 紙で考える課題

法 3 の商型 `TextII.ModThree` の元はいくつありますか。すべての整数を代表できる候補を挙げ、その候補で十分な理由と、異なる候補が同じ商の元を表さない理由を分けて説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

`TextII.ModThree` の元は `⟦0⟧`、`⟦1⟧`、`⟦2⟧` の **3 個**です。

**この三つで十分な理由**　商の元には整数の代表元 n があります。負の整数も含め、`n = 3q + r` と書けて、余り r は 0、1、2 のいずれかです。`n - r = 3q` なので `n ≈ r` です。第24問の `Quotient.sound` によって `⟦n⟧ = ⟦r⟧` となります。

**三つが異なる理由**　異なる二つの余りの差は ±1 または ±2 です。もし商の元が等しいなら、第25問の `Quotient.exact` によって差が 3 の倍数になります。これは矛盾です。したがって、候補に重複はありません。

</details>

## 第26問　法4の同値類の具体的な形

法 4 で r を代表元とする類を、整数 k を使って記述します。差の形と和の形を行き来するとき、倍率を変える必要はあるでしょうか。

```lean
example (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の x について、x が r の類に入るとは x−r = 4k となる整数 k があることです。両辺に r を加えれば x = 4k+r です。逆は r を引けばよいので二つの集合は一致します。

### Lean での証明

```lean
example (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  ext x
  simp only [TextII.class4, TextII.mem_eqClass, TextII.modRel, Set.mem_ofPred_eq]
  constructor
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
```

</details>

## 第27問　整数は剰余と合同

整数 n を 4 で割った余り `n % 4` が、n と同じ類を表すことを示します。商と余りの等式のどこに、4 の倍数が現れますか。

```lean
example (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
整数の除法により n = 4×(n / 4) + n % 4 です。余りを左に移すと、n と余りの差は商の 4 倍です。よって二つの整数は法 4 で合同です。

### Lean での証明

```lean
example (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  refine ⟨n / 4, ?_⟩
  omega
```

</details>

## 第28問　剰余は四通り

整数を正の 4 で割ります。負の整数を割るときも、余りはどの範囲に入るでしょうか。計算に進む前に、その範囲に入る整数を数えてみてください。

```lean
example (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
除法の余り r は 0 ≤ r < 4 を満たします。この範囲の整数は 0, 1, 2, 3 の四つだけです。たとえば −1 も 4×(−1)+3 なので余りは 3 です。

### Lean での証明

```lean
example (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega
```

</details>

## 第29問　同値類は四つの候補に限られる

候補が四つで足りることを示します。まず余りに代表元を替え、次に余りの四通りを調べます。

```lean
example (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n は余りと合同なので、同値類の代表元を n から n % 4 に替えられます。余りは 0, 1, 2, 3 のいずれかです。したがって任意の同値類が四つの候補に含まれます。

### Lean での証明

```lean
example (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  have hmod := TextII.mod4Remainder n
  have heq := (TextII.classEqIff (TextII.modRelEquiv 4) _ _).mp hmod
  have hr := TextII.mod4RemainderCases n
  rcases hr with h0 | h1 | h2 | h3
  left
  rw [h0] at heq
  exact heq
  right
  left
  rw [h1] at heq
  exact heq
  right
  right
  left
  rw [h2] at heq
  exact heq
  right
  right
  right
  rw [h3] at heq
  exact heq
```

</details>

## 第30問　四つの同値類は互いに異なる

第29問では候補が四つあれば足りることを示しました。今度はその四つがすべて異なることを示します。代表元の範囲から、二つの代表元の差をどこまで絞れますか。

```lean
example (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 以上 4 未満の二つの整数の差は −3 以上 3 以下です。もし類が等しければ差は 4 の倍数ですが、この範囲の 4 の倍数は 0 だけです。代表元が等しくなるので仮定に反します。

### Lean での証明

```lean
example (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  intro heq
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  rcases hr with ⟨k, hk⟩
  omega
```

</details>

### 紙で考える課題

`0 ≤ r < 4` と `0 ≤ s < 4` を両方とも外すと、異なる整数 r, s は必ず異なる同値類を表すでしょうか。反例を一組挙げ、法 4 での合同と同値類の等号を結び付けて説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

例えば `r = 0`、`s = 4` とします。二つは異なりますが、`0 - 4 = 4 × (−1)` なので法 4 で合同です。第11問の同値の順方向から `TextII.class4 0 = TextII.class4 4` が従います。

範囲を `0 ≤ r < 4`、`0 ≤ s < 4` に限ったときには、差の絶対値は 4 より小さく、4 の倍数なら 0 に限られます。範囲を外すと、例のように零でない 4 の倍数が差に現れます。

</details>

## 第31問　商集合を列挙する

同値類全体という集合と、四つの同値類を並べた集合を比べます。各候補を実際に生む代表元を示す向きも忘れないようにしましょう。

```lean
example : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の類は余りを代表元にして四候補のどれかに書けます。逆に各候補は 0, 1, 2, 3 のいずれかを代表元とするので、確かに同値類です。第30問の `TextII.mod4Distinct` により、この範囲で異なる余りは異なる類を表すので、ちょうど四つです。

### Lean での証明

```lean
example : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  ext S
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro hS
  rcases hS with ⟨n, heq⟩
  subst S
  exact TextII.mod4Four n
  intro hS
  rcases hS with h0 | h1 | h2 | h3
  subst S
  exact ⟨0, rfl⟩
  subst S
  exact ⟨1, rfl⟩
  subst S
  exact ⟨2, rfl⟩
  subst S
  exact ⟨3, rfl⟩
```

</details>

## 第32問　ブロック族が定める関係の所属条件

`TextII.blocks` は `{1, 3}` と `{2, 4}` からなるブロック族です。`{1, 2, 3, 4}` を分けていますが、例えば 0 を覆わないため、台集合を ℕ とする `TextII.IsPartition` は満たしません。

`TextII.sameBlock` はどんな集合族にも定義できます。二つの自然数が共通のブロックに入る条件を、二つの候補に分けて書きましょう。

```lean
example (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
共通のブロック S は `{1, 3}` か `{2, 4}` なので、どちらか一方に二つの数がともに属します。逆に、両方を含む候補があればそれが共通のブロックです。例えば 0 はどちらにも入らず、自分自身とも関係しません。この関係は ℕ 全体では反射的でないことも分かります。

### Lean での証明

```lean
example (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  constructor
  intro h
  rcases h with ⟨S, hS, ha, hb⟩
  rw [TextII.mem_blocks] at hS
  rcases hS with hS | hS
  subst S
  left
  exact ⟨ha, hb⟩
  subst S
  right
  exact ⟨ha, hb⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  rw [TextII.mem_blocks]
  left
  rfl
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  rw [TextII.mem_blocks]
  right
  rfl
```

</details>

## 第33問　ブロック族が定める関係を列挙する

第32問のブロック族が ℕ 上に定める関係を、順序対の集合として表します。どちらのブロックにも属さない数は、順序対の成分になれるでしょうか。同じ数を二度使う組も数えてみましょう。

`Set.mem_ofPred_eq` を使うと、右辺の列挙を入力し直さずに左辺の所属条件を取り出せます。

```lean
example : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`{1, 3}` の中では `(1, 1)`、`(1, 3)`、`(3, 1)`、`(3, 3)` の四組を作れます。`{2, 4}` でも同様に四組です。二つのブロックは交わらず、外の数はどちらの成分にも現れないので、関係に属する順序対はちょうど八組です。

### Lean での証明

```lean
example : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  ext p
  rcases p with ⟨a, b⟩
  rw [Set.mem_ofPred_eq]
  rw [TextII.blockRelIff]
  simp only [TextII.oddBlock, TextII.evenBlock]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [TextII.pairEqIff]
  omega
```

### 第11回のまとめ

#### 関係と分割の二つの往復

反射性・対称性・推移性を備えた関係が同値関係です。ある元と同値な元を集めた集合を同値類といい、同値類全体は元の型を重なりなく覆う分割になります。逆に、分割があれば「同じブロックに入る」という同値関係を作れます。

- 第21問では、関係から分割を作り、もう一度関係に戻しました。どの二つの元についても、同じ類に入ることと元の関係が成り立つことは同値です。
- 第23問では、分割から関係を作り、同値類を集め直しました。各ブロックはその中の元を代表元とする同値類に一致するので、元の分割が戻ります。

#### 代表元を取り替える

第12問では法 3 の同値類の代表元を 3 から 0 に、第29問では法 4 の同値類の代表元を整数 n から余り `n % 4` に替えました。同値類全体の集合が商集合です。Lean の商型 `Quotient` では一つの類を一つの元として扱い、代表元が同値なとき、ちょうど `⟦a⟧ = ⟦b⟧` が成り立ちます。

#### 証明を振り返る

この回では排中律による場合分けを使わず、定義や仮定から関係と所属を取り出して証明しました。第29問の四つの場合は、第28問で示した余りについての選言を分けたものです。

第14回「単射・全射・全単射」も終えたら、第16回「写像の合成と商集合」で、代表元を取り替えても写像の値が変わらないための条件を調べましょう。

</details>
