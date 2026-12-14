import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 27
Title "演習16.6：商写像の単射性の特徴付け"

Introduction "同値な元を区別できることと、同値な元が必ず等しいことは同値です。"

/-- 演習16.6：商写像の単射性の特徴付け。 -/
Statement {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  Hint "同値関係の両方向を証明します。"
  constructor
  Hint "商写像の単射性と同値な二元を仮定します。"
  intro hi a b hab
  Hint "単射性を利用して商型の等号に帰着します。"
  apply hi
  Hint "Quotient.sound で同値性を等号へ変換します。"
  exact Quotient.sound hab
  Hint "逆方向の仮定と単射性の証明に必要な二元を導入します。"
  intro h a b hab
  Hint "同値な元は等しいという仮定を適用します。"
  apply h a b
  Hint "Quotient.exact で商型の等号から同値性を得ます。"
  exact Quotient.exact hab

NewTheorem TextII.noMod4To3

Conclusion "商写像は常に全射なので、この条件は全単射性も特徴付けます。"
