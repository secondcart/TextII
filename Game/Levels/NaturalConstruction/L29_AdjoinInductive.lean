import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 29
Title "0 を補った集合の帰納性"

Introduction "
`A` が 1 を含み、後者で閉じているとします。第28問で補った 0 から後者に進むとき、どの仮定が役に立ちますか。
"

/-- 0 を補った集合の帰納性。 -/
Statement {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  Hint "初期条件と、後者に関する条件に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "0 は追加した側の条件を満たします。"
  Hint (hidden := true) "入力例　`exact Or.inr rfl`"
  exact Or.inr rfl
  Hint "後者を取る対象とその所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint "`{A}` の元なのか、追加した 0 なのかで分けます。"
  Hint (hidden := true) "入力例　`rcases {hn} with ha | heq`"
  rcases hn with ha | heq
  Hint "`{A}` の閉性から、後者がもとの側に入ると分かります。"
  Hint (hidden := true) "入力例　`exact Or.inl ({hStep} {n} {ha})`"
  exact Or.inl (hStep n ha)
  Hint "出発点を 0 に置き換えると、どの元の所属が残りますか。"
  Hint (hidden := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint "1 が `{A}` に属するという仮定を選言の左側に入れます。"
  Hint (hidden := true) "入力例　`exact Or.inl {h1}`"
  exact Or.inl h1

NewTheorem TextII.adjoinZeroInductive
DisabledTheorem TextII.adjoinZeroInductive

Conclusion "
### 証明を振り返る
0 は追加した元です。`A` の元から出発すれば閉性によりその後者は `A` に入ります。0 から出発すればその後者は 1 なので、`h1` によりやはり `A` に入ります。
"
