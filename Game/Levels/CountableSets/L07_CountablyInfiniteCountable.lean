import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 7
Title "可算無限なら可算"

Introduction "
「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

ここで示すのは `Countable α` です。
"

/-- 可算無限なら可算。 -/
Statement (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  Hint (strict := true) "自然数からαへの全単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "逆向きの単射によって可算性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Function.Injective.countable {e}.symm.injective`"
  exact Function.Injective.countable e.symm.injective

NewTheorem Function.Injective.countable TextII.countablyInfiniteOfCountable

Conclusion "
### 証明を振り返る
自然数との全単射を逆向きに読むと、各元に自然数を割り当てる単射が得られます。これで可算性の条件が満たされます。
"
