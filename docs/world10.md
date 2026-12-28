# 第10回　二項関係

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

「a が b と等しい」と「a が b より小さい」では、a と b を入れ替えたときに何が変わるでしょうか。

全29問。反射性・対称性・反対称性・推移性を例で判定することが目標です。証人や反例を自分で選んでから、各問の解説を開いてください。入力例とは別の証人や反例でも、条件を満たせば証明を完成できます。仮定やゴールが入力例のものと変わると、その後のヒントが表示されないことがあります。

第15・21・28問の紙の課題には、模範解答とは別に開ける解答例があります。

[通常の Lean で試す補助教材](../Test/World10Supplement.lean) では、紙の課題の内容を確認し、第20・21問を別の反例でも試せます。

## 第1問　順序対の集合：大小関係の成立

第9回の直積を使って、二つの元の間の関係を表します。`TextII.lessPairs` は、第一成分が第二成分より小さい自然数の組をすべて集めた集合です。組のどちらの成分を左辺に置くでしょうか。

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

第1問の順序対の成分を入れ替えました。大きさを比べる向きはどう変わるでしょうか。`∉` を所属の否定として読みましょう。

```lean
example : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(2, 1) が属するためには 2 < 1 が必要です。第1問の組 (1, 2)を入れ替えるだけで、この所属は成立しなくなります。

### Lean での証明

```lean
example : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  change ¬ ((2 : ℕ) < 1)
  norm_num
```

</details>

## 第3問　有限集合上の関係は直積の部分集合

`TextII.smallSet` は自然数の集合 `{1, 2, 3}` です。`TextII.smallLess` は両成分がこの集合に属し、第一成分が第二成分より小さい順序対を集めます。直積への所属には、この三条件のうちどれが必要でしょうか。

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

順序対を集合に入れるかどうかを、二つの引数を持つ命題関数 `R : α → β → Prop` で表すこともできます。ここでは整数の大小を比べる `TextII.lessRel` を使います。

```lean
example : TextII.lessRel 2 5 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`TextII.lessRel` は、第一の整数が第二の整数より小さいかを調べます。2 と 5 をこの順に渡すと `2 < 5` となるので、関係が成り立ちます。

### Lean での証明

```lean
example : TextII.lessRel 2 5 := by
  unfold TextII.lessRel
  norm_num
```

</details>

## 第5問　命題関数から順序対の集合へ

`TextII.setOfRelation R` は、関係 R を満たす順序対を集めた集合です。組 `(a, b)` の第一成分と第二成分を順に R に渡すと、どんな命題になりますか。

```lean
example {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`TextII.setOfRelation R` への所属条件は、組の二成分が R を満たすことです。`(a, b)` の成分は順に a と b なので、条件はちょうど `R a b` です。両辺は定義から一致します。

### Lean での証明

```lean
example {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  rfl
```

</details>

## 第6問　順序対の集合から命題関数へ

今度は順序対の集合 S から出発します。`TextII.relationOfSet S` に a と b をこの順に渡したとき、どの組の所属を調べることになるでしょうか。

```lean
example {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
S に対応する関係は、二つの引数を順に組にして、その組が S に属するかを調べます。a と b を渡すと `(a, b) ∈ S` となるので、両辺は定義から一致します。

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

`TextII.RelSymm R` は、`R a b` から `R b a` が従うという性質です。通常の Lean では、等号 `hab : a = b` の向きを `hab.symm`（`Eq.symm hab`）で逆にできます。ゲームでは既習の `rw` で等号の左右をそろえてみましょう。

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

`RelTrans R` は `R a b` と `R b c` から `R a c` を導けることです。等号の場合は a=b, b=c をつなぎます。`hab.trans hbc` でも書けますが、ゲームでは既習の `rw` を使います。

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

第3問の `TextII.smallLess` では有限集合上の `<` を調べました。ここからは自然数全体で、等号も許す `≤` を調べます。`TextII.leRel a b` は `a ≤ b` を表します。

```lean
example : TextII.RelRefl TextII.leRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの自然数 a についても `a ≤ a` が成り立ちます。同じ数を両辺に置いてもよい点が `<` との違いです。

### Lean での証明

```lean
example : TextII.RelRefl TextII.leRel := by
  unfold TextII.RelRefl
  intro a
  exact le_refl a
```

</details>

## 第13問　自然数の順序：対称性の反例

自然数の順序で、二つの数を入れ替えても不等式は必ず成り立つでしょうか。対称性を仮定し、逆向きにすると成り立たない組を探しましょう。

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

第13問では一方の不等式から逆向きの不等式が従うかを調べました。今度は両向きの不等式を仮定します。二つの自然数にはどんな制約が生じるでしょうか。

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

第11問では二つの等号をつなぎました。不等式でも、中間の数がどちらの辺に現れているかに注目してみましょう。

```lean
example : TextII.RelTrans TextII.leRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`a ≤ b` と `b ≤ c` をつなぐと `a ≤ c` が従います。自然数の `≤` は反射性・反対称性・推移性を満たし、対称性は満たしません。

### Lean での証明

```lean
example : TextII.RelTrans TextII.leRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  exact le_trans hab hbc
```

</details>

### 紙で考える課題

集合 `{1, 2, 3}` 上で `a ≤ b` を満たす順序対 `(a, b)` をすべて書き出してください。反射性・対称性・反対称性・推移性をそれぞれ満たすか、理由を添えて表にしましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

第一成分を固定し、それ以上の数を第二成分に選びます。第一成分が 1 なら 3 組、2 なら 2 組、3 なら 1 組で、全部で 6 組です。

`{(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)}`

| 性質 | 判定 | 順序対で確かめる理由 |
| --- | --- | --- |
| 反射性 | ○ | `(1, 1)`、`(2, 2)`、`(3, 3)` がすべてあります。 |
| 対称性 | × | `(1, 2)` があるのに `(2, 1)` はありません。 |
| 反対称性 | ○ | 入れ替えた組もあるのは、二つの成分が等しいときだけです。 |
| 推移性 | ○ | `(1, 2)` と `(2, 3)` をつなぐ `(1, 3)` があります。ほかのつなぎ方では、少なくとも一方が同じ数の組なので、もう一方の組がそのまま残ります。 |

第3問の `<` では、二つの成分が等しい 3 組が抜けます。この違いが反射性の判定に表れます。

</details>

## 第16問　整数の整除関係：成立

`TextII.dvdRel a b` は、`b = a * k` を満たす整数 k が存在するという意味です。数学の `a ∣ b` に当たります。どちらが割る数で、どちらが割られる数でしょうか。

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

第16問で割る数と割られる数を交換します。今度は `2 = 6 * k` を満たす整数 k が存在すると仮定してみましょう。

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

どんな整数も自分自身を割り切るでしょうか。割り算で商を求めようとすると、割る数が零のときに困ります。定義にある掛け算の等式に戻って考えましょう。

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

a が b を割り切り、b が c を割り切るとします。二つの仮定からそれぞれ倍率を取り出し、c を a の何倍と書けるか考えましょう。

```lean
example : TextII.RelTrans TextII.dvdRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`b = a * k` と `c = b * l` から、代入によって `c = (a * k) * l = a * (k * l)` が得られます。二つの倍率の積も整数です。割り算をしないので、a が零でも同じ議論が通ります。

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

整除関係が対称なら、割る数と割られる数をいつでも交換できるはずです。その主張を否定するには、どんな組を選べばよいでしょうか。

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

第20問では一方向だけ整除が成り立つ組を探しました。反対称性を否定するには、両方向に割り切り合うのに等しくない整数が必要です。どんな組があるでしょうか。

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

### 紙で考える課題

対象を正の整数に限ると、整除関係が反対称になるのはなぜでしょうか。正の整数 a と b が互いに割り切るとき、二つの倍率の符号に注目して説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

正の整数 a と b が互いに割り切るとします。整数 k と l を使って `b = a * k`、`a = b * l` と書けます。

a と b はともに正なので、k が零以下なら b が零以下になってしまいます。したがって k は正の整数で、少なくとも 1 です。同様に l も少なくとも 1 です。

そこで `a ≤ a * k = b`、`b ≤ b * l = a` となります。大小関係の反対称性から `a = b` が従います。これで、正の整数に限った整除関係の反対称性が示せました。

整数全体では倍率が負でも許されます。第21問の 1 と −1 では両方の倍率が −1 なので、上の不等式を導くことができません。

</details>

## 第22問　差が偶数となる関係：成立

`TextII.evenDiff a b` は、`a - b = 2 * k` となる整数 k があるという意味です。差を取る順序に注意して、二つの奇数の例を調べましょう。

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

## 第23問　差が偶数となる関係：反射性

同じ整数を関係の両方の引数に入れてみましょう。元の整数が偶数か奇数かによって、差を表す証人を変える必要はあるでしょうか。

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

## 第24問　差が偶数となる関係：対称性

二つの整数を入れ替えると、引き算の順序が逆になります。元の差が偶数だという仮定を、逆向きの差にどう生かせるでしょうか。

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

## 第25問　差が偶数となる関係：反対称性の反例

第24問で、差が偶数なら順序を入れ替えても関係が保たれると分かりました。両向きに関係する二つの整数は、必ず同じ数でしょうか。

```lean
example : ¬ TextII.RelAntisymm TextII.evenDiff := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
例えば 0 と 2 を取ります。差は一方が −2、他方が 2 なので、両方向の関係が成り立ちます。しかし 0 と 2 は等しくないので反対称性が破れます。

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

## 第26問　差が偶数となる関係：推移性

第19問では二つの整除関係をつなぎました。今度は `a - b` と `b - c` が偶数だという二つの等式を使って、両端の差を調べます。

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

## 第27問　厳密な大小関係は反射的でない

第12問で扱った `≤` と、整数上の `<` を比べます。どの整数も自分自身より小さい、という主張を否定するには何を示せばよいでしょうか。

```lean
example : ¬ TextII.RelRefl TextII.lessRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
反射性を仮定すると、すべての整数が自分自身より小さいことになります。例えば 0 を代入すると `0 < 0` となり、矛盾します。反射性はすべての元についての主張なので、この一例で否定できます。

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

## 第28問　厳密な大小関係の反対称性

第27問の関係が反対称かどうかを調べます。`a < b` と `b < a` が同時に成り立つと仮定すると、何が起こるでしょうか。

```lean
example : TextII.RelAntisymm TextII.lessRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`a < b` と `b < a` が同時に成り立つと、推移性から `a < a` が従い、矛盾します。したがって、両方を仮定して `a = b` を結論する含意は成り立ちます。第27問と合わせると、反射性がなくても反対称性は成り立つと分かります。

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

### 紙で考える課題

対称性と反対称性を同時に満たす関係を一つ挙げ、両方の定義を確かめてください。さらに、対称でも反対称でもない関係を一つ挙げて、「対称でない」と「反対称である」の違いを説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**両方を満たす例**には等号があります。`a = b` なら `b = a` なので対称です。また、`a = b` と `b = a` を仮定すると、結論の `a = b` はすでに仮定にあるので反対称です。

別の例は整数上の空関係です。どの組でも `R a b` は偽なので、対称性と反対称性の含意はどちらも成り立ちます。ただし `R a a` も成り立たないので、反射的ではありません。

**どちらも満たさない例**は整数全体の整除関係です。

- 第20問では、1 が 2 を割り切るのに 2 は 1 を割り切らないので、対称性が破れます。
- 第21問では、1 と −1 が互いに割り切るのに等しくないので、反対称性が破れます。

「対称でない」ことは、片方向だけ関係する組を一つ見つければ示せます。「反対称である」ためには、両方向に関係するどの組でも二つの元が等しくなければなりません。二つの判定では、調べる組の条件が違います。

</details>

## 第29問　総仕上げ：三つの性質を組み合わせる

差が偶数となる関係について、反射性・対称性・推移性を組み合わせます。第23・24・26問で得た定理を使いましょう。第11回では、この三つを備えた関係を同値関係と呼びます。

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

### 第10回のまとめ

#### 四つの性質を読み分ける

- 反射性は、どの a についても `R a a` が成り立つことです。
- 対称性は、`R a b` から `R b a` が従うことです。
- 反対称性は、`R a b` と `R b a` の両方から `a = b` が従うことです。
- 推移性は、`R a b` と `R b c` から `R a c` が従うことです。

どれもすべての元についての主張です。条件を満たしても結論が成り立たない例が一つあれば、その性質を否定できます。

#### 関係ごとに比べる

| 関係 | 反射性 | 対称性 | 反対称性 | 推移性 |
| --- | --- | --- | --- | --- |
| 等号 | ○ | ○ | ○ | ○ |
| 自然数の `≤` | ○ | × | ○ | ○ |
| 整数の整除 | ○ | × | × | ○ |
| 整数の差が偶数 | ○ | ○ | × | ○ |
| 整数の `<` | × | × | ○ | ○ |

第10問の等号は対称かつ反対称です。一方、第20・21問で見た整数の整除はどちらも満たしません。対称性では片方向から逆方向を導き、反対称性では最初から両方向を仮定します。第28問の `<` は、両方向が同時に成り立たないため反対称です。

#### 証明を振り返る

この回の証明では、排中律で場合分けせずに、定義から必要な等式や不等式を取り出しました。性質を否定するときも、選んだ反例に仮定を適用して矛盾を導けます。

同じものとみなせる条件に関心があれば第11回の同値関係へ、比較の仕方に関心があれば第12回の順序関係へ進みましょう。

</details>
