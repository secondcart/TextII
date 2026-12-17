# 第10回　二項関係

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全29問。反射性・対称性・反対称性・推移性を例で判定することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World10Supplement.lean)

## 第1問　順序対の集合：大小関係の成立

二項関係は直積の部分集合です。`lessPairs` は自然数全体で第一成分が第二成分より小さい順序対を集めます。有限集合上の関係とは範囲が異なります。

```lean
example : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
関係を順序対の集合として表すと、(1, 2) の所属は 1 < 2 と同じ意味です。左の数を第一成分に置きます。

### Lean での証明

```lean
example : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  change (1 : ℕ) < 2
  norm_num
```

</details>

## 第2問　順序を逆にすると関係は成立しない

第一成分と第二成分を交換すると、関係が成立するとは限りません。

式を整理して `¬2 < 1` という形で考えてみましょう。

```lean
example : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(2, 1) が属するためには 2 < 1 が必要です。前問の組を入れ替えるだけで、この所属は成立しなくなります。

### Lean での証明

```lean
example : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  change ¬ ((2 : ℕ) < 1)
  norm_num
```

</details>

## 第3問　有限集合上の関係は直積の部分集合

`smallSet` は自然数 1,2,3 の集合です。`smallLess` は両成分が `smallSet` に属し、第一成分が第二成分より小さい順序対の集合です。

```lean
example : TextII.smallLess ⊆ Set.prod TextII.smallSet TextII.smallSet := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
関係に含まれる各組の両成分はともに台集合に属します。大小の条件を忘れても直積に属するための二条件は残ります。

### Lean での証明

```lean
example : TextII.smallLess ⊆ Set.prod TextII.smallSet TextII.smallSet := by
  intro p hp
  exact ⟨hp.1, hp.2.1⟩
```

</details>

## 第4問　命題関数としての二項関係

`R : α → β → Prop` は二つの対象を順に受け取って命題を返します。`lessRel` は整数上の厳密な大小関係です。

```lean
example : TextII.lessRel 2 5 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
この関係は、第一の整数が第二の整数より小さいという条件で定義されている。2 と 5 をこの順に代入すれば 2 < 5 となり、実際に成り立つ。

### Lean での証明

```lean
example : TextII.lessRel 2 5 := by
  unfold TextII.lessRel
  norm_num
```

</details>

## 第5問　命題関数から順序対の集合へ

`setOfRelation R` は R を満たす順序対すべてからなる集合です。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
関係 R に対応する集合は、第一成分と第二成分が R を満たす順序対を集めたものである。(a,b) の二成分はそれぞれ a と b なので、所属の条件はちょうど R(a,b) となる。

### Lean での証明

```lean
example {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  rfl
```

</details>

## 第6問　順序対の集合から命題関数へ

`relationOfSet S` は二つの成分を受け取り、組が S に属するという命題を返します。

```lean
example {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
順序対の集合 S に対応する関係は、二つの入力を順に組にして S に入るかを調べるものと定めた。入力が a と b なら調べるのは (a,b) の所属だから、両辺は同じ命題である。

### Lean での証明

```lean
example {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  rfl
```

</details>

## 第7問　等号の反射性

`RelRefl R` は任意の a について `R a a` が成立することです。`fun a b : α => a = b` は等号を関係として表す関数です。

```lean
example {α : Type*} : TextII.RelRefl (fun a b : α => a = b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
等号を関係に選ぶと、反射性の主張は「すべての a について a = a」となります。二つの場所に同じ元を入れるのが要点です。

### Lean での証明

```lean
example {α : Type*} : TextII.RelRefl (fun a b : α => a = b) := by
  unfold TextII.RelRefl
  intro a
  rfl
```

</details>

## 第8問　部分集合上の反射性

`RelReflOn A R` は A の元だけについて反射性を要求します。型全体での反射性から、任意の部分集合上の反射性が従います。

```lean
example {α : Type*} (A : Set α) (R : α → α → Prop) (h : TextII.RelRefl R) : TextII.RelReflOn A R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全体で任意の元が自分自身と関係するなら、A の元も例外ではありません。反射性は台集合を狭めても保たれます。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (R : α → α → Prop) (h : TextII.RelRefl R) : TextII.RelReflOn A R := by
  unfold TextII.RelReflOn
  intro a ha
  unfold TextII.RelRefl at h
  exact h a
```

</details>

## 第9問　等号の対称性

`RelSymm R` は `R a b` なら `R b a` が成立することです。等号の向きを逆にする `hab.symm` は `Eq.symm hab` と同じ意味です。

```lean
example {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a = b という等式の左右を交換すれば b = a です。元の組を逆にしても関係が成り立つので、等号は対称的です。

### Lean での証明

```lean
example {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  unfold TextII.RelSymm
  intro a b hab
  rw [hab]
```

</details>

## 第10問　等号の反対称性

`RelAntisymm R` は `R a b` と `R b a` の両方が成立するなら a = b となることです。対称性の否定ではありません。

```lean
example {α : Type*} : TextII.RelAntisymm (fun a b : α => a = b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
等号の場合、反対称性の仮定の一方がすでに a = b です。等号は対称性と反対称性を両方満たす例です。

### Lean での証明

```lean
example {α : Type*} : TextII.RelAntisymm (fun a b : α => a = b) := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  exact hab
```

</details>

## 第11問　等号の推移性

`RelTrans R` は `R a b` と `R b c` から `R a c` を導けることです。等号の場合は a=b, b=c をつなぎます。`hab.trans hbc` や `calc` でも書けますが、ゲームでは既習の `rw` を使います。

```lean
example {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a = b と b = c があれば、中間の b を通して a = c が得られます。推移性はこの二つの等式をつなぐ性質です。

### Lean での証明

```lean
example {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rw [hab]
  exact hbc
```

</details>

## 第12問　自然数の順序：反射性

`leRel a b` は自然数 a ≤ b を表します。有限集合上の例を自然数全体に一般化します。

```lean
example : TextII.RelRefl TextII.leRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の自然数 a に対して a ≤ a が成り立ちます。等しい場合も許すことが、狭い不等号との違いです。

### Lean での証明

```lean
example : TextII.RelRefl TextII.leRel := by
  unfold TextII.RelRefl
  intro a
  exact le_refl a
```

</details>

## 第13問　自然数の順序：対称性の反例

1 ≤ 2 は真ですが、2 ≤ 1 は偽です。対称性を仮定すると矛盾することを示します。

途中で `TextII.leRel 1 2` が分かると、どの条件に使えるでしょうか。

```lean
example : ¬ TextII.RelSymm TextII.leRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 ≤ 2 は真ですが、逆向きの 2 ≤ 1 は偽です。対称性はすべての組を対象にするため、一組の反例で否定できます。

### Lean での証明

```lean
example : ¬ TextII.RelSymm TextII.leRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.leRel 1 2 := Nat.le_succ 1
  have h21 : TextII.leRel 2 1 := h 1 2 h12
  change (2 : ℕ) ≤ 1 at h21
  norm_num at h21
```

</details>

## 第14問　自然数の順序：反対称性

a ≤ b と b ≤ a が同時に成立すれば a = b です。

式を整理して `∀ (a b : ℕ), TextII.leRel a b → TextII.leRel b a → a = b` という形で考えてみましょう。

```lean
example : TextII.RelAntisymm TextII.leRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a ≤ b と b ≤ a が同時に成り立つと、どちらも相手より大きくはなれません。したがって a = b です。

### Lean での証明

```lean
example : TextII.RelAntisymm TextII.leRel := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  exact le_antisymm hab hba
```

</details>

## 第15問　自然数の順序：推移性

a ≤ b と b ≤ c なら a ≤ c です。

ここで示すのは `TextII.RelTrans TextII.leRel` です。

```lean
example : TextII.RelTrans TextII.leRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a ≤ b ≤ c のとき、間の b を取り除いて a ≤ c と結論できます。ここまでで自然数の順序の三つの基本性質がそろいました。

### Lean での証明

```lean
example : TextII.RelTrans TextII.leRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  exact le_trans hab hbc
```

</details>

## 第16問　整数の整除関係：成立

`dvdRel a b` は、ある整数 k が存在して b = a*k となることです。数学の a ∣ b と同じ意味です。

```lean
example : TextII.dvdRel 2 6 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
6 = 2 × 3 なので、整除の定義に現れる整数として 3 を選べます。割り切れることはこの商の存在で表されます。

### Lean での証明

```lean
example : TextII.dvdRel 2 6 := by
  unfold TextII.dvdRel
  refine ⟨3, ?_⟩
  norm_num
```

</details>

## 第17問　整数の整除関係：不成立

6 が 2 を割り切ると仮定し、整数 k が存在することに矛盾を導きます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example : ¬ TextII.dvdRel 6 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 = 6k を満たす整数 k は存在しません。k が正なら右辺は 6 以上、0 以下なら右辺も 0 以下だからです。

### Lean での証明

```lean
example : ¬ TextII.dvdRel 6 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega
```

</details>

## 第18問　整数の整除関係：反射性

任意の整数 a について a = a*1 です。0 も含めて成立します。

式を整理して `∀ (a : ℤ), TextII.dvdRel a a` という形で考えてみましょう。

```lean
example : TextII.RelRefl TextII.dvdRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの整数 a に対しても a = a × 1 です。a = 0 でも同じ式が使えるので、整除関係は整数全体で反射的です。

### Lean での証明

```lean
example : TextII.RelRefl TextII.dvdRel := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.dvdRel
  refine ⟨1, ?_⟩
  ring
```

</details>

## 第19問　整数の整除関係：推移性

b = a*k, c = b*l なら c = a*(k*l) です。証人の積を選ぶことが重要です。

```lean
example : TextII.RelTrans TextII.dvdRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
b = am、c = bn と書くと c = a(mn) です。二つの商の積が、両端の整除関係を示す新しい商になります。

### Lean での証明

```lean
example : TextII.RelTrans TextII.dvdRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.dvdRel
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring
```

</details>

## 第20問　整数の整除関係：対称性の反例

1 は 2 を割り切りますが、2 は 1 を割り切りません。

途中で `TextII.dvdRel 1 2` が分かると、どの条件に使えるでしょうか。

```lean
example : ¬ TextII.RelSymm TextII.dvdRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 は 2 を割り切りますが、2 は 1 を割り切りません。整除関係では、約数と倍数の役割を自由には交換できません。

### Lean での証明

```lean
example : ¬ TextII.RelSymm TextII.dvdRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  rcases h21 with ⟨k, hk⟩
  omega
```

</details>

## 第21問　整数の整除関係：反対称性の反例

1 と -1 は互いに割り切りますが、等しくありません。正の自然数上の場合と区別してください。

```lean
example : ¬ TextII.RelAntisymm TextII.dvdRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 と −1 は互いに相手の −1 倍ですが、等しくありません。符号の違いを許す整数上では整除の反対称性が破れます。

### Lean での証明

```lean
example : ¬ TextII.RelAntisymm TextII.dvdRel := by
  intro h
  unfold TextII.RelAntisymm at h
  have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩
  have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩
  have hbad : (1 : ℤ) = -1 := h 1 (-1) h1 h2
  norm_num at hbad
```

</details>

## 第22問　差が偶数となる関係：成立

`evenDiff a b` は a-b = 2*k となる整数 k が存在することです。1 と 3 はどちらも奇数です。

```lean
example : TextII.evenDiff 1 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 − 3 = −2 は 2 の整数倍です。差が負でも偶数であれば、この二つの整数は関係します。

### Lean での証明

```lean
example : TextII.evenDiff 1 3 := by
  unfold TextII.evenDiff
  refine ⟨-1, ?_⟩
  norm_num
```

</details>

## 第23問　反射性

a-a は常に偶数です。定義に従って証人を構成しましょう。

式を整理して `∀ (a : ℤ), TextII.evenDiff a a` という形で考えてみましょう。

```lean
example : TextII.RelRefl TextII.evenDiff := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
どの整数 a でも a−a = 0 = 2×0 です。差が偶数になるための整数として 0 を選べます。したがってどの a も自分自身と関係をもちます。

### Lean での証明

```lean
example : TextII.RelRefl TextII.evenDiff := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.evenDiff
  refine ⟨0, ?_⟩
  ring
```

</details>

## 第24問　対称性

a-b = 2*k なら b-a = 2*(-k) です。証人の符号を逆にします。

式を整理して `∀ (a b : ℤ), TextII.evenDiff a b → TextII.evenDiff b a` という形で考えてみましょう。

```lean
example : TextII.RelSymm TextII.evenDiff := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a−b = 2k を満たす整数 k を取ります。順序を入れ替えると b−a = −(a−b) = 2(−k) となります。−k も整数であるため、逆向きの関係も成り立ちます。

### Lean での証明

```lean
example : TextII.RelSymm TextII.evenDiff := by
  unfold TextII.RelSymm
  intro a b hab
  rcases hab with ⟨k, hk⟩
  unfold TextII.evenDiff
  refine ⟨-k, ?_⟩
  omega
```

</details>

## 第25問　反対称性の反例

0 と 2 は異なりますが差はどちら向きも偶数です。

途中で `TextII.evenDiff 0 2` が分かると、どの条件に使えるでしょうか。

```lean
example : ¬ TextII.RelAntisymm TextII.evenDiff := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 と 2 を取ります。差は一方が −2、他方が 2 なので、両方向の関係が成り立ちます。しかし 0 と 2 は等しくないので反対称性が破れます。

### Lean での証明

```lean
example : ¬ TextII.RelAntisymm TextII.evenDiff := by
  intro h
  unfold TextII.RelAntisymm at h
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  norm_num at hbad
```

</details>

## 第26問　推移性

a-b = 2*k, b-c = 2*l なら a-c = 2*(k+l) です。整除関係の推移性と比較してください。

```lean
example : TextII.RelTrans TextII.evenDiff := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a−b = 2k、b−c = 2l を足すと a−c = 2(k+l) です。中間の b が消え、k+l は整数です。よって最初と最後の整数の差も偶数になります。

### Lean での証明

```lean
example : TextII.RelTrans TextII.evenDiff := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.evenDiff
  refine ⟨k + l, ?_⟩
  omega
```

</details>

## 第27問　補充演習：厳密な大小関係は反射的でない

反射性を否定するには、自分自身と関係にない元を一つ選べば十分です。

途中で `TextII.lessRel 0 0` が分かると、どの条件に使えるでしょうか。

```lean
example : ¬ TextII.RelRefl TextII.lessRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
反射的なら、どの整数も自分自身より小さいことになる。特に 0 を代入して 0 < 0 を得るが、これは偽である。一つの反例だけで反射性を否定できる。

### Lean での証明

```lean
example : ¬ TextII.RelRefl TextII.lessRel := by
  intro h
  unfold TextII.RelRefl at h
  have h0 : TextII.lessRel 0 0 := h 0
  change (0 : ℤ) < 0 at h0
  norm_num at h0
```

</details>

## 第28問　補充演習：厳密な大小関係の反対称性

厳密な大小関係も反対称的です。a < b と b < a は同時に成立しないためです。対称性の否定とは異なることを確認します。

```lean
example : TextII.RelAntisymm TextII.lessRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a < b と b < a を同時に仮定すれば、推移性により a < a となり矛盾する。したがって両方を仮定して a = b を導くという含意は成り立つ。反射性がなくても反対称性は成立し得る。

### Lean での証明

```lean
example : TextII.RelAntisymm TextII.lessRel := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  change a < b at hab
  change b < a at hba
  omega
```

</details>

## 第29問　総仕上げ：三つの性質を組み合わせる

差が偶数となる関係で証明した三つの定理を再利用します。この三つの性質を備えた関係を、次回は同値関係として学びます。

```lean
example : TextII.RelRefl TextII.evenDiff ∧ TextII.RelSymm TextII.evenDiff ∧ TextII.RelTrans TextII.evenDiff := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自分との差は 0、向きを逆にした差は元の差の符号を変えた数、両端の差は隣り合う二つの差の和です。どの操作でも偶数性が保たれるので同値関係になります。

### Lean での証明

```lean
example : TextII.RelRefl TextII.evenDiff ∧ TextII.RelSymm TextII.evenDiff ∧ TextII.RelTrans TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  constructor
  exact TextII.evenDiffSymm
  exact TextII.evenDiffTrans
```

</details>
