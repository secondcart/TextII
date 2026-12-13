import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 6
Title "冪集合の包含"

Introduction "A ⊆ B なら A の部分集合は B の部分集合でもあります。集合を取る intro と元を取る intro を区別しましょう。"

/-- 冪集合の包含。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (hAB : A ⊆ B) : Set.powerset A ⊆ Set.powerset B := by
  Hint "冪集合の任意の元 S は集合です。"
  intro S hS
  Hint "仮定を部分集合の関係に展開します。"
  change S ⊆ A at hS
  Hint "ゴールも部分集合の関係に展開します。"
  change S ⊆ B
  Hint "今度は S の任意の元 x を取ります。"
  intro x hx
  Hint "S ⊆ A を使って x ∈ A を得ます。"
  have hxA : x ∈ A := hS hx
  Hint "A ⊆ B を使って x ∈ B を得ます。"
  exact hAB hxA

Conclusion "二段階の包含と、二種類の型を確認しました。"
