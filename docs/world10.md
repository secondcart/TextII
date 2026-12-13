# 第10ワールド「二項関係」

第23回講座（Math215 第II巻第10章、本文166〜168ページ、演習10.2）に対応。全29問、ヒント123件。

一般の二項関係は `α → β → Prop`、同一型上の四性質は `TextII.RelRefl` 等で表す。任意の部分集合上の反射性は `TextII.RelReflOn` を使う。対称性と反対称性は互いの否定ではない。

| 関係 | 反射 | 対称 | 反対称 | 推移 |
|---|---|---|---|---|
| 等号 | ○ | ○ | ○ | ○ |
| 自然数の ≤ | ○ | × | ○ | ○ |
| 整数の < | × | × | ○ | ○ |
| 整数の整除 | ○ | × | × | ○ |
| 整数の差が偶数 | ○ | ○ | × | ○ |

整除の推移性の証人は k*l、偶数差の推移性の証人は k+l。講座の calc と h.symm/h.trans およびライブラリ既存述語の例は `Test/World10Supplement.lean` に収録。新規タクティク・import Mathlib は追加しない。

## 模範解答

### 1. 順序対の集合：大小関係の成立

二項関係は直積の部分集合です。lessPairs は自然数全体で第一成分が第二成分より小さい順序対を集めます。教科書の有限集合上の関係とは範囲が異なります。

```lean
example : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  change (1 : ℕ) < 2
  norm_num
```

順序対の所属を不等式へ翻訳できました。

### 2. 順序を逆にすると関係は成立しない

第一成分と第二成分を交換すると、関係が成立するとは限りません。

```lean
example : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  change ¬ ((2 : ℕ) < 1)
  norm_num
```

順序対の向きが関係の成立に影響します。

### 3. 有限集合上の関係は直積の部分集合

smallSet は自然数 1,2,3 の集合です。smallLess は両成分が smallSet に属し、第一成分が第二成分より小さい順序対の集合です。

```lean
example : TextII.smallLess ⊆ Set.prod TextII.smallSet TextII.smallSet := by
  intro p hp
  change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet ∧ p.1 < p.2 at hp
  change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet
  exact ⟨hp.1, hp.2.1⟩
```

集合 A 上の関係が A × A の部分集合であることを確認しました。

### 4. 命題関数としての二項関係

R : α → β → Prop は二つの対象を順に受け取って命題を返します。lessRel は整数上の厳密な大小関係です。

```lean
example : TextII.lessRel 2 5 := by
  unfold TextII.lessRel
  norm_num
```

関係を定義したら、unfold で元の命題に戻せます。

### 5. 命題関数から順序対の集合へ

setOfRelation R は R を満たす順序対すべてからなる集合です。

```lean
example {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  rfl
```

二つの表現は所属条件のレベルで一致します。

### 6. 順序対の集合から命題関数へ

relationOfSet S は二つの成分を受け取り、組が S に属するという命題を返します。

```lean
example {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  rfl
```

集合と命題関数は同じ関係を表現できます。

### 7. 等号の反射性

RelRefl R は任意の a について R a a が成立することです。fun a b : α => a = b は等号を関係として表す関数です。

```lean
example {α : Type*} : TextII.RelRefl (fun a b : α => a = b) := by
  unfold TextII.RelRefl
  intro a
  rfl
```

反射性は全称命題の証明です。

### 8. 部分集合上の反射性

RelReflOn A R は A の元だけについて反射性を要求します。型全体での反射性から、任意の部分集合上の反射性が従います。

```lean
example {α : Type*} (A : Set α) (R : α → α → Prop) (h : TextII.RelRefl R) : TextII.RelReflOn A R := by
  unfold TextII.RelReflOn
  intro a ha
  unfold TextII.RelRefl at h
  exact h a
```

反射性を調べる対象の範囲を区別しましょう。

### 9. 等号の対称性

RelSymm R は R a b なら R b a が成立することです。等号の向きを逆にする hab.symm は Eq.symm hab と同じ意味です。

```lean
example {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  unfold TextII.RelSymm
  intro a b hab
  rw [hab]
```

対称性は関係の向きを交換できる性質です。

### 10. 等号の反対称性

RelAntisymm R は R a b と R b a の両方が成立するなら a = b となることです。対称性の否定ではありません。

```lean
example {α : Type*} : TextII.RelAntisymm (fun a b : α => a = b) := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  exact hab
```

等号は対称的でも反対称的でもあります。

### 11. 等号の推移性

RelTrans R は R a b と R b c から R a c を導けることです。等号の場合は a=b, b=c をつなぎます。hab.trans hbc や calc でも書けますが、ゲームでは既習の rw を使います。

```lean
example {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rw [hab]
  exact hbc
```

推移性は二つの関係をつなぐ性質です。

### 12. 自然数の順序：反射性

leRel a b は自然数 a ≤ b を表します。教科書の有限集合上の例を自然数全体に一般化します。

```lean
example : TextII.RelRefl TextII.leRel := by
  unfold TextII.RelRefl
  intro a
  change a ≤ a
  exact le_refl a
```

任意の自然数 a は a ≤ a を満たします。

### 13. 自然数の順序：対称性の反例

1 ≤ 2 は真ですが、2 ≤ 1 は偽です。対称性を仮定すると矛盾することを示します。

```lean
example : ¬ TextII.RelSymm TextII.leRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.leRel 1 2 := Nat.le_succ 1
  have h21 : TextII.leRel 2 1 := h 1 2 h12
  change (2 : ℕ) ≤ 1 at h21
  norm_num at h21
```

対称性を否定するには一組の反例で十分です。

### 14. 自然数の順序：反対称性

a ≤ b と b ≤ a が同時に成立すれば a = b です。

```lean
example : TextII.RelAntisymm TextII.leRel := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  change a ≤ b at hab
  change b ≤ a at hba
  exact le_antisymm hab hba
```

対称性は不成立ですが、反対称性は成立します。

### 15. 自然数の順序：推移性

a ≤ b と b ≤ c なら a ≤ c です。

```lean
example : TextII.RelTrans TextII.leRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  change a ≤ b at hab
  change b ≤ c at hbc
  change a ≤ c
  exact le_trans hab hbc
```

自然数の順序は反射的・反対称的・推移的です。

### 16. 整数の整除関係：成立

dvdRel a b は、ある整数 k が存在して b = a*k となることです。数学の a ∣ b と同じ意味です。

```lean
example : TextII.dvdRel 2 6 := by
  unfold TextII.dvdRel
  refine ⟨3, ?_⟩
  norm_num
```

整除の証明では商に当たる整数を証人として与えます。

### 17. 整数の整除関係：不成立

6 が 2 を割り切ると仮定し、整数 k が存在することに矛盾を導きます。

```lean
example : ¬ TextII.dvdRel 6 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega
```

omega は整数の線形算術に使えます。変数どうしの積を一般に解くものではありません。

### 18. 整数の整除関係：反射性

任意の整数 a について a = a*1 です。0 も含めて成立します。

```lean
example : TextII.RelRefl TextII.dvdRel := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.dvdRel
  refine ⟨1, ?_⟩
  ring
```

反射性のための証人はいつも 1 です。

### 19. 整数の整除関係：推移性

b = a*k, c = b*l なら c = a*(k*l) です。証人の積を選ぶことが重要です。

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

整除の推移性では二つの証人を掛け合わせます。

### 20. 整数の整除関係：対称性の反例

1 は 2 を割り切りますが、2 は 1 を割り切りません。

```lean
example : ¬ TextII.RelSymm TextII.dvdRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  rcases h21 with ⟨k, hk⟩
  omega
```

整除関係は整数上では対称的ではありません。

### 21. 整数の整除関係：反対称性の反例

1 と -1 は互いに割り切りますが、等しくありません。正の自然数上の場合と区別してください。

```lean
example : ¬ TextII.RelAntisymm TextII.dvdRel := by
  intro h
  unfold TextII.RelAntisymm at h
  have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩
  have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩
  have hbad : (1 : ℤ) = -1 := h 1 (-1) h1 h2
  norm_num at hbad
```

双方向の関係と二つの対象が異なることが反対称性の反例です。

### 22. 差が偶数となる関係：成立

evenDiff a b は a-b = 2*k となる整数 k が存在することです。1 と 3 はどちらも奇数です。

```lean
example : TextII.evenDiff 1 3 := by
  unfold TextII.evenDiff
  refine ⟨-1, ?_⟩
  norm_num
```

差が偶数になることを具体的な証人で確認しました。

### 23. 演習10.2(1)：反射性

a-a は常に偶数です。定義に従って証人を構成しましょう。

```lean
example : TextII.RelRefl TextII.evenDiff := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.evenDiff
  refine ⟨0, ?_⟩
  ring
```

反射性は成立します。証人は 0 です。

### 24. 演習10.2(2)：対称性

a-b = 2*k なら b-a = 2*(-k) です。証人の符号を逆にします。

```lean
example : TextII.RelSymm TextII.evenDiff := by
  unfold TextII.RelSymm
  intro a b hab
  rcases hab with ⟨k, hk⟩
  unfold TextII.evenDiff
  refine ⟨-k, ?_⟩
  omega
```

対称性は成立します。証人 -k は元の証人から作りました。

### 25. 演習10.2(3)：反対称性の反例

0 と 2 は異なりますが差はどちら向きも偶数です。

```lean
example : ¬ TextII.RelAntisymm TextII.evenDiff := by
  intro h
  unfold TextII.RelAntisymm at h
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  norm_num at hbad
```

反対称性は成立しません。対称性が成立することとは矛盾しません。

### 26. 演習10.2(4)：推移性

a-b = 2*k, b-c = 2*l なら a-c = 2*(k+l) です。整除関係の推移性と比較してください。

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

推移性は成立します。整除では証人の積、偶数差では証人の和を使いました。

### 27. 補充演習：厳密な大小関係は反射的でない

反射性を否定するには、自分自身と関係にない元を一つ選べば十分です。

```lean
example : ¬ TextII.RelRefl TextII.lessRel := by
  intro h
  unfold TextII.RelRefl at h
  have h0 : TextII.lessRel 0 0 := h 0
  change (0 : ℤ) < 0 at h0
  norm_num at h0
```

0 < 0 は偽です。すべての元について反例を示す必要はありません。

### 28. 補充演習：厳密な大小関係の反対称性

厳密な大小関係も反対称的です。a < b と b < a は同時に成立しないためです。対称性の否定とは異なることを確認します。

```lean
example : TextII.RelAntisymm TextII.lessRel := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  change a < b at hab
  change b < a at hba
  omega
```

仮定が同時に成立し得ない含意は真です。

### 29. 総仕上げ：三つの性質を組み合わせる

演習10.2で証明した三つの定理を再利用します。この三つの性質を備えた関係を、次回は同値関係として学びます。

```lean
example : TextII.RelRefl TextII.evenDiff ∧ TextII.RelSymm TextII.evenDiff ∧ TextII.RelTrans TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  constructor
  exact TextII.evenDiffSymm
  exact TextII.evenDiffTrans
```

関係そのものの性質を証明できました。次回は同値関係と商集合です。
