# 第2回　否定・連言・選言

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全16問。否定・連言・選言を組み立て、仮定から必要な情報を取り出すことが目標です。各問の解答は必要なときだけ開いてください。

## 第1問　否定の定義と矛盾

`¬ P` は定義上 `P → False` です。否定を証明するには、その中身を仮定して `False` を示します。今回は P とその否定が同時に成り立たないことを証明します。`False` は命題で、`false` は `Bool` の値です。

```lean
example (P : Prop) : ¬ (P ∧ ¬ P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P と ¬P がともに成り立つとすると、P の証明を ¬P に渡して矛盾を得ます。Lean で ¬P を P → `False` と読むのは、この使い方を表しています。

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

`TextII.inside x` は `x > 0 ∧ x < 1` と定義した命題関数です。第1回で学んだ命題関数を、連言と組み合わせます。両方の不等式が仮定にあります。

```lean
example (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`inside` の定義を開くと、x が 0 より大きく、かつ 1 より小さいという二条件になる。仮定の一つ目が下端に関する条件で、二つ目が上端に関する条件なので、両者を合わせればよい。

連言を証明するには両方を示します。`constructor` の後は先頭のゴールから順に処理します。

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

6 は偶数であり3の倍数でもあります。`Even n` はある整数 k が存在して n = k + k となる命題、`3 ∣ n` は n = 3 * k となる整数 k が存在する命題です。今回は両方の命題と、それらの選言がすべて真であることを示します。

```lean
example : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P,Q の真理値の組は (真,真)、(真,偽)、(偽,真)、(偽,偽) の4通りです。連言は最初の組だけ真、選言は最後の組以外すべて真です。今回の6は最初の組に対応します。

### Lean での証明

```lean
example : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  constructor
  refine ⟨3, ?_⟩
  norm_num
  constructor
  refine ⟨2, ?_⟩
  norm_num
  left
  refine ⟨3, ?_⟩
  norm_num
```

</details>

## 第6問　命題の真偽による場合分け

`by_cases hp : P` は P が成り立つ場合と成り立たない場合に分けます。任意の命題 P についてこの場合分けを行うときは、古典論理の排中律を利用できます。今回のゴールそのものが排中律です。

```lean
example (P : Prop) : P ∨ ¬ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
P が真なら選言の左が、P が偽なら右が成り立ちます。ここで二つの場合を尽くせるという根拠は古典論理の排中律です。この操作は、与えられた P が実際にどちらかを計算するものではありません。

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

「両方が成り立つわけではない」は「少なくとも一方が成り立たない」と同値です。順方向では P の真偽で場合分けし、逆方向では与えられた選言を場合分けします。複数ゴールは Typewriter で先頭から順に解きます。

```lean
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P と Q が両立しないとします。P が偽なら ¬P、P が真なら Q は偽なので ¬Q です。逆に少なくとも一方が偽なら、両方真とはなり得ません。順方向で P の真偽による場合分けを使いました。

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

## 第8問　De Morganの法則：選言の否定

「P または Q ではない」は「P も Q も成り立たない」と同値です。順方向ではそれぞれの否定を作ります。逆方向では選言を仮定して、その各場合で矛盾を示します。

```lean
example (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P または Q が成り立たないとします。もし P が真なら選言を作れるので矛盾し、Q についても同様です。逆に両方が偽なら、選言のどちらの枝からも矛盾が出ます。この議論に排中律は要りません。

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

第7問と同じ命題ですが、今度は別の証明方針を学びます。P,Q の真偽の組は4通りしかありません。真理値表の4行（真真、真偽、偽真、偽偽）を場合分けで再現し、各行を `simp [hp, hq]` で簡約します。

```lean
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
4行の比較で十分なのは、論理式の真理値が P と Q の真理値だけで決まるからです。`simp` が各行の簡約を担当し、人が4通りの場合分けを行いました。第7問の構造的な証明と比較してください。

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

## 第11問　反例：両方は成り立たないと両方とも成り立たない

2 は偶数ですが3の倍数ではありません。従って「偶数かつ3の倍数ではない」は真ですが、「偶数でも3の倍数でもない」は偽です。今回は前者と後者の否定を一緒に証明します。

```lean
example : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) ∧ ¬ (¬ Even (2 : ℤ) ∧ ¬ (3 ∣ (2 : ℤ))) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 は偶数であり、3 の倍数ではありません。よって「両方が真というわけではない」は真ですが、「両方が偽」は偽です。条件の一方だけが成り立つとき、二つの否定の違いが見えます。

### Lean での証明

```lean
example : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) ∧ ¬ (¬ Even (2 : ℤ) ∧ ¬ (3 ∣ (2 : ℤ))) := by
  constructor
  intro h
  rcases h with ⟨he, h3⟩
  rcases h3 with ⟨k, hk⟩
  omega
  intro h
  rcases h with ⟨hne, hn3⟩
  apply hne
  refine ⟨1, ?_⟩
  norm_num
```

</details>

## 第12問　連言

ここからはP(n) を n が偶数、Q(n) を n が3の倍数とします。まず P(n) ∧ Q(n) を日本語で読んでから証明しましょう。

```lean
example (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n が偶数である証明と、3 が n を割り切る証明を一組にすれば、両方が成立することを示せます。どちらを先に渡すかは連言の左右で決まります。

### Lean での証明

```lean
example (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  constructor
  exact he
  exact h3
```

</details>

## 第13問　選言

P(n) ∨ Q(n) を日本語で読みましょう。仮定は連言です。第3問と同じ考え方を整数の命題に使います。今回は右側を使う方針を練習します。

```lean
example (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮定から、n が偶数であることと 3 の倍数であることが同時に分かる。後者が成り立つだけで「偶数または 3 の倍数」と言える。ここでの「または」は両方が成り立つ場合も含む。

### Lean での証明

```lean
example (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  rcases h with ⟨he, h3⟩
  right
  exact h3
```

</details>

## 第14問　選言の否定

¬ (P(n) ∨ Q(n)) を日本語で読みましょう。第8問で証明した一般法則の定理 `TextII.deMorganOr` に具体的な命題を代入します。

```lean
example (n : ℤ) : ¬ (Even n ∨ 3 ∣ n) ↔ (¬ Even n ∧ ¬ (3 ∣ n)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n が偶数か 3 の倍数なら選言が成り立ってしまうので、選言を否定すれば両方とも否定される。逆にそれぞれを否定できれば、選言のどちらが成り立っても矛盾する。

### Lean での証明

```lean
example (n : ℤ) : ¬ (Even n ∨ 3 ∣ n) ↔ (¬ Even n ∧ ¬ (3 ∣ n)) := by
  exact TextII.deMorganOr (Even n) (3 ∣ n)
```

</details>

## 第15問　連言の否定

¬ (P(n) ∧ Q(n)) を日本語で読みましょう。第7問の一般法則を利用します。第14問の式との違いを意識してください。

```lean
example (n : ℤ) : ¬ (Even n ∧ 3 ∣ n) ↔ (¬ Even n ∨ ¬ (3 ∣ n)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
両方同時には成り立たないとする。n が偶数でなければよい。偶数なら 3 の倍数ではあり得ない。逆にどちらか一つでも否定されれば、両方が成り立つという仮定に矛盾する。

### Lean での証明

```lean
example (n : ℤ) : ¬ (Even n ∧ 3 ∣ n) ↔ (¬ Even n ∨ ¬ (3 ∣ n)) := by
  exact TextII.deMorganAnd (Even n) (3 ∣ n)
```

</details>

## 第16問　分配法則

命題変数が三つなので、真理値表は8行あります。まず紙で P,Q,R の真偽を8通り並べ、左右の真理値が一致することを確かめましょう（紙の課題はクリア判定外）。Leanでは連言・選言の構造を利用した証明を行います。

逆向きで選言を組に入れるとき、`Or.inl hq` は Q の証明から、`Or.inr hr` は R の証明から、それぞれ Q ∨ R の証明を作ります。

```lean
example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
左辺から P を残し、Q と R の場合に分けて P をそれぞれに添えます。逆に二つの連言のどちらを得ても P は取り出せ、残った成分から Q または R が従います。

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
