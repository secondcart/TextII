# 第2回　否定・連言・選言

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全16問。否定・連言・選言を組み立て、仮定から必要な情報を取り出すことが目標です。各問の解答は必要なときだけ開いてください。

第12〜16問では紙で考える課題も用意しました。課題の解答例と Lean の模範解答は別々に開けます。

## 第1問　否定の定義と矛盾

`¬ P` は定義上 `P → False` です。否定を証明するには、その中身を仮定して `False` を示します。今回は P とその否定が同時に成り立たないことを証明します。`False` は命題で、`false` は `Bool` の値です。

```lean
example (P : Prop) : ¬ (P ∧ ¬ P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`P` と `¬ P` がともに成り立つと仮定しました。`¬ P` は `P → False` なので、`hnp : ¬ P` に `hp : P` を渡すと `hnp hp : False` が得られ、矛盾します。

最初の `change` は、`¬ (P ∧ ¬ P)` を `(P ∧ ¬ P) → False` と書いて、否定の意味を目に見える形にしたものです。二つは定義上同じなので、`change` を省き、最初から `intro h` と入力しても証明を進められます。

### Lean での証明

```lean
example (P : Prop) : ¬ (P ∧ ¬ P) := by
  change (P ∧ ¬ P) → False
  intro h
  rcases h with ⟨hp, hnp⟩
  apply hnp
  exact hp
```

</details>

## 第2問　命題関数と連言

`TextII.inside` は実数を受け取る命題関数です。`TextII.inside x` は、`x` が開区間 (0, 1) に入ることを表す命題で、`x > 0 ∧ x < 1` と定義されています。

連言を証明するには、左右の条件を両方とも示します。二つの仮定がどちらの条件に当たるかを確かめましょう。

```lean
example (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮定から `x > 0` と `x < 1` がともに成り立ちます。したがって `x` は開区間 (0, 1) に入ります。

`constructor` は連言の左右を別々のゴールにします。すでに左右の証明があるときは、`unfold TextII.inside` のあとに `exact And.intro h₀ h₁` と入力しても証明できます。`And.intro` は左の証明と右の証明を、この順で受け取って連言の証明を作ります。

### Lean での証明

```lean
example (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  unfold TextII.inside
  constructor
  exact h₀
  exact h₁
```

</details>

## 第3問　連言から選言を導く

数学の「または」は両方が真の場合を含みます。P と Q の両方が成り立つとき、P または Q も成り立ちます。今回は左側を使います。

```lean
example (P Q : Prop) (h : P ∧ Q) : P ∨ Q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`left` は Q が偽であると主張する操作ではありません。P の証明があれば選言全体を証明できるという意味です。`right` と Q の証明を使う別解もあります。

### Lean での証明

```lean
example (P Q : Prop) (h : P ∧ Q) : P ∨ Q := by
  rcases h with ⟨hp, hq⟩
  left
  exact hp
```

</details>

## 第4問　選言を場合分けする

連言の仮定からは二つの証明を同時に取り出せますが、選言の仮定からは取り出せません。P の場合と Q の場合に分け、各場合で Q ∨ P を示します。

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`rcases h with ⟨hp, hq⟩` と `rcases h with hp | hq` の違いは、連言の分解と選言の場合分けです。後者ではどちらの場合も結論を示します。

### Lean での証明

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  right
  exact hp
  left
  exact hq
```

</details>

## 第5問　両方真でも選言は真

6 は偶数で、しかも 3 の倍数です。`Even n` はある整数 `k` について `n = k + k` と書けること、`3 ∣ n` はある整数 `k` について `n = 3 * k` と書けることです。

ゴールには `Even (6 : ℤ)` が二度現れます。第1回第4問の `have` で証明に名前を付けておくと、同じ計算を繰り返さずに済みます。存在を示すときは、`⟨証人, by タクティク⟩` の形で証人と条件の証明を一緒に渡せます。

```lean
example : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`6 = 3 + 3` なので 6 は偶数です。`6 = 3 * 2` なので 3 の倍数でもあります。両方の条件が成り立つこの場合も、数学の「または」は真です。

最初に偶数性の証明に `he` と名前を付けました。一度目の `exact he` は外側の連言の左を、二度目の `exact he` は最後の選言で選んだ左側を証明しています。

### Lean での証明

```lean
example : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  have he : Even (6 : ℤ) := ⟨3, by norm_num⟩
  constructor
  exact he
  constructor
  refine ⟨2, ?_⟩
  norm_num
  left
  exact he
```

</details>

## 第6問　排中律と by_cases の仕組み

古典論理では、任意の命題 `P` について「`P` が成り立つか、`P` が成り立たないかのどちらかである」と考えます。これを排中律といい、`P ∨ ¬ P` と書きます。

今回は、`by_cases` が排中律をどう使うかを確かめます。ここでは `P` を判定する方法を仮定していないので、`by_cases hp : P` は古典論理の排中律を使って二つの場合を用意します。排中律をほかの論理規則だけから導く練習ではありません。

最初の場合には `hp : P` が、次の場合には `hp : ¬ P` が加わります。それぞれ選言のどちら側を示せるでしょうか。

```lean
example (P : Prop) : P ∨ ¬ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`hp : P` を受け取った場合は左を、`hp : ¬ P` を受け取った場合は右を選べば、どちらでも `P ∨ ¬ P` が得られます。

二つの場合で尽くせる根拠は、最初の `by_cases` が使った排中律です。ここでは、すでに使える排中律を選言の形で書き表しました。同じ原理を直接使うなら `exact Classical.em P` の一手です。どちらの方法でも、具体的に `P` が真か偽かを計算したわけではありません。

### Lean での証明

```lean
example (P : Prop) : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp
```

</details>

## 第7問　De Morganの法則：連言の否定

「`P` と `Q` が両方とも成り立つ」という主張を否定すると、少なくとも一方は成り立たないと言えます。これは連言の否定に関する De Morgan の法則です。

順方向では第6問のように `P` の真偽で場合を分けます。逆方向では、仮定として受け取った選言を使って場合を分けます。二つの根拠の違いに注目しましょう。

```lean
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`P` と `Q` は両立しないとします。`P` が偽なら `¬ P` が得られます。`P` が真なら、`Q` まで真だと矛盾するので `¬ Q` が得られます。

順方向 `¬ (P ∧ Q) → ¬ P ∨ ¬ Q` では、第6問の排中律を使って `P` の真偽で場合を分けました。この向きは一般に、直観主義論理の規則だけでは証明できません。

逆方向では `¬ P ∨ ¬ Q` がすでに仮定にあります。どちらの場合も `P ∧ Q` と矛盾するので、排中律を持ち出す必要はありません。

### Lean での証明

```lean
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  constructor
  intro h
  by_cases hp : P
  right
  intro hq
  apply h
  constructor
  exact hp
  exact hq
  left
  exact hp
  intro h hpq
  rcases hpq with ⟨hp, hq⟩
  rcases h with hnp | hnq
  apply hnp
  exact hp
  apply hnq
  exact hq
```

</details>

<details>
<summary>発展　連言の否定にはどこまで強い原理が必要か</summary>

この解答では `P ∨ ¬ P` を使いました。実は、すべての命題 `P` について `¬ P ∨ ¬ ¬ P` が成り立つという、もう少し弱い原理でも十分です。これを**弱排中律**と呼びます。

`¬ (P ∧ Q)` を仮定します。`¬ P` が成り立つ場合はそのまま左側が得られます。`¬ ¬ P` が成り立つ場合に `Q` を仮定すると、`P` は `Q` と両立しないので `¬ P` が得られ、矛盾します。よってこの場合は `¬ Q` が従います。

逆に、連言の否定から二つの否定の選言を得る規則がすべての命題に使えるとしましょう。`Q` に `¬ P` を入れ、第1問で示した `¬ (P ∧ ¬ P)` に適用すると、弱排中律 `¬ P ∨ ¬ ¬ P` が得られます。

[補助教材の Lean 証明](../Test/World02Supplement.lean) で両方向を確認できます。用語については [nLab の weak excluded middle](https://ncatlab.org/nlab/show/weak+excluded+middle) も参照できます。

</details>

## 第8問　De Morganの法則：選言の否定

「`P` または `Q` が成り立つ」という主張を否定してみましょう。`P` が成り立つだけでも、`Q` が成り立つだけでも、もとの選言を作れてしまいます。

順方向では `¬ P` と `¬ Q` を一つずつ示します。逆方向では選言を仮定して、そのどちらの場合にも矛盾することを示します。

```lean
example (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`¬ (P ∨ Q)` を仮定します。`P` が成り立つと左から `P ∨ Q` を作れて矛盾します。同様に `Q` が成り立つと右から作れて矛盾します。したがって `¬ P ∧ ¬ Q` が得られます。

逆に `¬ P` と `¬ Q` がそろっていれば、`P ∨ Q` のどちらの場合にも矛盾します。ここで `rcases` が分けるのは、仮定として受け取った選言です。第7問の順方向と違い、今回はどちらの向きにも排中律は要りません。

### Lean での証明

```lean
example (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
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
  intro h
  rcases h with ⟨hnp, hnq⟩
  intro hpq
  rcases hpq with hp | hq
  apply hnp
  exact hp
  apply hnq
  exact hq
```

</details>

## 第9問　真理値表をLeanで再現する

第7問の連言の否定を、今度は真理値表で確かめます。古典論理では `P` も `Q` もそれぞれ真か偽のどちらかです。そこで `by_cases` を使って、真真・真偽・偽真・偽偽の4通りを調べます。

`simp [hp, hq]` は、その行で得た仮定 `hp` と `hq` を使って式を簡約します。入力の前に、同値の両辺がその行で真になるか偽になるかを予想してみましょう。

```lean
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
両辺が偽になるのは `P` と `Q` がともに真の行だけです。残りの3行では、少なくとも一方が偽なので、両辺とも真です。

第7問の順方向では `P` だけで場合を分けました。今回は `P` と `Q` のそれぞれに排中律を使い、すべての場合を4行に分けました。各行に入ってから、`simp [hp, hq]` で仮定を使って式を簡約しました。

### Lean での証明

```lean
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  by_cases hp : P
  by_cases hq : Q
  simp [hp, hq]
  simp [hp, hq]
  by_cases hq : Q
  simp [hp, hq]
  simp [hp, hq]
```

</details>

## 第10問　開区間の外側を表す

0 < x < 1 の否定は x ≤ 0 または x ≥ 1 です。両端の0と1を含みます。一般的な De Morgan の法則を不等式に適用し、`not_lt`（¬ a < b と b ≤ a の同値）で書き換えます。

```lean
example (x : ℝ) : ¬ (x > 0 ∧ x < 1) ↔ (x ≤ 0 ∨ x ≥ 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 < x < 1 が成り立たないのは、下端を超えないか、上端に届くか超える場合です。したがって x ≤ 0 または 1 ≤ x です。端点の 0 と 1 もそれぞれの側に含まれます。

### Lean での証明

```lean
example (x : ℝ) : ¬ (x > 0 ∧ x < 1) ↔ (x ≤ 0 ∨ x ≥ 1) := by
  rw [TextII.deMorganAnd (x > 0) (x < 1)]
  rw [not_lt, not_lt]
```

</details>

## 第11問　反例：連言の否定から二つの否定が従うか

`P` を「`n` は偶数である」、`Q` を「`n` は 3 の倍数である」とします。次の二つを読み比べましょう。

- `¬ (P ∧ Q)` は「`n` が偶数かつ 3 の倍数である」という主張全体を否定します。
- `¬ P ∧ ¬ Q` は「`n` は偶数でも 3 の倍数でもない」と、二つの条件をそれぞれ否定します。

前者から後者がいつでも従う、という推論を反例で否定します。第1回第4問と同じように、前提が真で結論が偽になる整数を一つ探しましょう。

```lean
example : ¬ (∀ n : ℤ, ¬ (Even n ∧ 3 ∣ n) → (¬ Even n ∧ ¬ (3 ∣ n))) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
反例として `n = 2` を取ります。2 は 3 の倍数ではありません。したがって「2 は偶数かつ 3 の倍数である」という主張は偽で、その否定である前提は真です。

一方、`2 = 1 + 1` なので 2 は偶数です。よって結論「2 は偶数でも 3 の倍数でもない」は偽です。前提が真で結論が偽になる整数があるので、すべての整数でこの含意が成り立つという主張は誤りです。

`simp [h3]` で使ったのは「連言の右側が偽なら、左側の真偽にかかわらず連言全体が偽になる」という事実です。`h3` から `3 ∣ (2 : ℤ)` が偽だと分かるので、この段階では 2 が偶数かどうかを調べずに `hNotBoth` を示せます。

`h 2 hNotBoth` から得た連言の左側 `hbad.1` が偶数性を否定しています。第7問で確かめた通り、`¬ (P ∧ Q)` から一般に言えるのは `¬ P ∨ ¬ Q` です。

### Lean での証明

```lean
example : ¬ (∀ n : ℤ, ¬ (Even n ∧ 3 ∣ n) → (¬ Even n ∧ ¬ (3 ∣ n))) := by
  intro h
  have h3 : ¬ (3 ∣ (2 : ℤ)) := by norm_num
  have hNotBoth : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) := by simp [h3]
  have hbad := h 2 hNotBoth
  apply hbad.1
  refine ⟨1, ?_⟩
  norm_num
```

</details>

## 第12問　演習：偶数かつ3の倍数

ここからの4問では、整数 `n` について `Even n` と `3 ∣ n` を扱います。前者を `P(n)`、後者を `Q(n)` と書きます。

まず `P(n) ∧ Q(n)` を日本語で読んでみましょう。Lean では `he` と `h3` を使って二つの条件を組み合わせます。

```lean
example (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮定から `n` が偶数であることと、3 が `n` を割り切ることが分かります。二つの証明を左右の順に組にすれば、連言が得られます。

第2問で見た `And.intro` を使えば、`exact And.intro he h3` とも書けます。

### Lean での証明

```lean
example (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  constructor
  exact he
  exact h3
```

</details>

### 紙で考える課題

`P(n) ∧ Q(n)`、すなわち `Even n ∧ 3 ∣ n` を日本語で読みましょう。これが成り立つ整数を一つ挙げて、両方の条件を確かめましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

「`n` は偶数であり、かつ 3 の倍数である」と読めます。例えば 6 は `6 = 3 + 3` と書けるので偶数であり、`6 = 3 * 2` と書けるので 3 の倍数でもあります。

</details>

## 第13問　演習：偶数または3の倍数

第12問と同じく、`P(n)` は「`n` は偶数である」、`Q(n)` は「`n` は 3 の倍数である」を表します。`P(n) ∨ Q(n)` を日本語で読みましょう。

仮定は連言で、ゴールは選言です。第3問では左側を使いました。今回は右側を使ってみましょう。

```lean
example (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`n` は偶数で、かつ 3 の倍数だと仮定しました。このうち 3 の倍数であることだけでも、選言の右側が成り立ちます。今回は左側も成り立つので、左を選んでも証明できます。

### Lean での証明

```lean
example (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  rcases h with ⟨he, h3⟩
  right
  exact h3
```

</details>

### 紙で考える課題

`P(n) ∨ Q(n)`、すなわち `Even n ∨ 3 ∣ n` を日本語で読みましょう。左だけ、右だけ、両方が成り立つ整数を一つずつ挙げましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

「`n` は偶数であるか、または 3 の倍数である」と読めます。

| 条件 | 例 | 確かめ方 |
|---|---|---|
| 左だけが真 | 2 | 偶数で、3 では割り切れない |
| 右だけが真 | 3 | 奇数で、3 で割り切れる |
| 両方が真 | 6 | 2 でも 3 でも割り切れる |

数学の「または」はこの3通りを含みます。

</details>

## 第14問　演習：4の倍数でも9の倍数でもないことを示す

整数 `n` について、「`n` は偶数または 3 の倍数である」という主張全体を否定したのが仮定 `h` です。このとき `n` が 4 の倍数だったら、どちらの条件と矛盾しますか。9 の倍数だったらどうでしょうか。

第8問の `TextII.deMorganOr` を使い、仮定とゴールに現れる選言の否定をそれぞれ二つの条件に分けましょう。`rw [定理名] at h` は仮定 `h` を、`rw [定理名]` はゴールを書き換えます。

```lean
example (n : ℤ) (h : ¬ (Even n ∨ 3 ∣ n)) : ¬ (4 ∣ n ∨ 9 ∣ n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮定と De Morgan の法則から、`n` は偶数でも 3 の倍数でもありません。

もし `n = 4 * k` なら、`n = 2 * k + 2 * k` なので `n` は偶数です。これは矛盾です。また、`n = 9 * k` なら、`n = 3 * (3 * k)` なので `n` は 3 の倍数です。これも矛盾です。したがって `n` は 4 の倍数でも 9 の倍数でもありません。

仮定を書き換えると二つの否定が使えるようになり、ゴールを書き換えると二つの否定をそれぞれ示すことになります。

### Lean での証明

```lean
example (n : ℤ) (h : ¬ (Even n ∨ 3 ∣ n)) : ¬ (4 ∣ n ∨ 9 ∣ n) := by
  rw [TextII.deMorganOr] at h
  rw [TextII.deMorganOr]
  constructor
  intro h4
  apply h.1
  rcases h4 with ⟨k, hk⟩
  refine ⟨2 * k, ?_⟩
  omega
  intro h9
  apply h.2
  rcases h9 with ⟨k, hk⟩
  refine ⟨3 * k, ?_⟩
  omega
```

</details>

### 紙で考える課題

仮定 `¬ (Even n ∨ 3 ∣ n)` と結論 `¬ (4 ∣ n ∨ 9 ∣ n)` を、それぞれ否定の範囲が分かる日本語で読みましょう。結論から仮定も導けるでしょうか。

<details>
<summary>紙の課題の解答例を開く</summary>

仮定 `¬ (P(n) ∨ Q(n))` は「`n` は偶数でも 3 の倍数でもない」、結論は「`n` は 4 の倍数でも 9 の倍数でもない」と読めます。

逆向きは成り立ちません。例えば 2 は 4 の倍数でも 9 の倍数でもないので、結論を満たします。しかし 2 は偶数なので、もとの仮定を満たしません。

</details>

## 第15問　演習：6の倍数でない整数と連言の否定

`n` は 6 の倍数でないとします。`n` が偶数である可能性は残っています。3 の倍数である可能性も残っています。では、二つが同時に起こることはあるでしょうか。

ゴールは「少なくとも一方が成り立たない」という選言です。第7問の `TextII.deMorganAnd` を右から左に使って、連言の否定に戻してみましょう。`rw [← 定理名]` で同値を逆向きに使えます。

```lean
example (n : ℤ) (h : ¬ (6 ∣ n)) : ¬ Even n ∨ ¬ (3 ∣ n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`n` が偶数で、かつ 3 の倍数だと仮定します。2 と 3 は互いに素なので、`n` はその積 6 の倍数です。これは仮定に反します。したがって `n` は偶数でないか、または 3 の倍数ではありません。

`P` を `Even n`、`Q` を `3 ∣ n` とします。`rw [← TextII.deMorganAnd]` の `←` は、ゴールを右辺の `¬ P ∨ ¬ Q` から左辺の `¬ (P ∧ Q)` に書き換える向きです。証明を前提から読むと、`¬ (P ∧ Q)` から `¬ P ∨ ¬ Q` を導いています。これが第7問で排中律を使って示した順方向です。

この向きを使うと、どちらの否定を示すか先に選ばずに済みます。二つの条件を同時に仮定し、偶数の定義から `n = k + k` を取り出すと、`omega` はこの等式と `3 ∣ n` から `6 ∣ n` を示せます。

### Lean での証明

```lean
example (n : ℤ) (h : ¬ (6 ∣ n)) : ¬ Even n ∨ ¬ (3 ∣ n) := by
  rw [← TextII.deMorganAnd]
  intro hboth
  apply h
  rcases hboth with ⟨he, h3⟩
  rcases he with ⟨k, hk⟩
  omega
```

</details>

### 紙で考える課題

`¬ (6 ∣ n)` を仮定しています。書き換え後の `¬ (Even n ∧ 3 ∣ n)` と、もとの結論 `¬ Even n ∨ ¬ (3 ∣ n)` をそれぞれ日本語で読みましょう。どちらの否定が成り立つかを先に決められないのはなぜでしょうか。

<details>
<summary>紙の課題の解答例を開く</summary>

仮定は「`n` は 6 の倍数ではない」です。`¬ (P(n) ∧ Q(n))` は「`n` が偶数であり、かつ 3 の倍数でもある、ということはない」と読めます。`¬ P(n) ∨ ¬ Q(n)` は「`n` は偶数でないか、または 3 の倍数でない」です。

例えば `n = 2` なら右の否定だけが成り立ち、`n = 3` なら左の否定だけが成り立ちます。どちらも 6 の倍数ではないので、仮定だけでは左右の一方に決められません。`n = 5` なら両方の否定が成り立ちます。

</details>

## 第16問　分配法則

共通の条件 `P` を、選言の二つの側にそれぞれ付けても意味が変わらないことを証明します。紙では `P`、`Q`、`R` の真偽を8通り並べ、左右の真理値を比較してみましょう。Lean では連言と選言の構造を使います。

逆向きで、`Or.inl hq` は `Q` の証明から、`Or.inr hr` は `R` の証明から、それぞれ `Q ∨ R` の証明を作ります。

```lean
example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`P ∧ (Q ∨ R)` から、まず `P` と `Q ∨ R` を取り出します。`Q` の場合は `P ∧ Q`、`R` の場合は `P ∧ R` が得られるので、右辺が成り立ちます。

逆に、`P ∧ Q` と `P ∧ R` のどちらの場合も `P` が得られます。もう一方の成分から `Q ∨ R` を作れば、左辺が成り立ちます。どちらの向きも、与えられた選言を分けるだけで証明できました。

### Lean での証明

```lean
example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  constructor
  intro h
  rcases h with ⟨hp, hqr⟩
  rcases hqr with hq | hr
  left
  exact ⟨hp, hq⟩
  right
  exact ⟨hp, hr⟩
  intro h
  rcases h with hpq | hpr
  rcases hpq with ⟨hp, hq⟩
  exact ⟨hp, Or.inl hq⟩
  rcases hpr with ⟨hp, hr⟩
  exact ⟨hp, Or.inr hr⟩
```

</details>

### 紙で考える課題

`P`、`Q`、`R` の真偽を8通り並べて、`P ∧ (Q ∨ R)` と `(P ∧ Q) ∨ (P ∧ R)` の真理値表を作りましょう。左右の列は全行で一致しますか。

<details>
<summary>紙の課題の解答例を開く</summary>

先に `Q ∨ R`、`P ∧ Q`、`P ∧ R` を計算してから、左辺と右辺を比べます。

| `P` | `Q` | `R` | `Q ∨ R` | 左辺 `P ∧ (Q ∨ R)` | `P ∧ Q` | `P ∧ R` | 右辺 `(P ∧ Q) ∨ (P ∧ R)` |
|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|
| 真 | 真 | 真 | 真 | 真 | 真 | 真 | 真 |
| 真 | 真 | 偽 | 真 | 真 | 真 | 偽 | 真 |
| 真 | 偽 | 真 | 真 | 真 | 偽 | 真 | 真 |
| 真 | 偽 | 偽 | 偽 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 真 | 真 | 真 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 真 | 偽 | 真 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 偽 | 真 | 真 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 偽 | 偽 | 偽 | 偽 | 偽 | 偽 | 偽 |

左右の列は8行すべてで一致します。`P` が偽なら両辺とも偽で、`P` が真なら両辺の真理値は `Q ∨ R` と一致します。

</details>
