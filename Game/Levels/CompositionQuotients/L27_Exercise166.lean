import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 27
Title "演習16.6：商写像の単射性の特徴付け"

Introduction "同値な元を区別できることと、同値な元が必ず等しいことは同値です。"

/-- 演習16.6：商写像の単射性の特徴付け。 -/
Statement {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  Hint "同値関係の両方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "商写像の単射性と同値な二元を仮定します。"
  Hint (hidden := true) "入力例：`intro hi a b hab`。変数名は画面に合わせてください。"
  intro hi a b hab
  Hint "単射性を利用して商型の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply hi`。変数名は画面に合わせてください。"
  apply hi
  Hint "Quotient.sound で同値性を等号へ変換します。"
  Hint (hidden := true) "入力例：`exact Quotient.sound hab`。変数名は画面に合わせてください。"
  exact Quotient.sound hab
  Hint "逆方向の仮定と単射性の証明に必要な二元を導入します。"
  Hint (hidden := true) "入力例：`intro h a b hab`。変数名は画面に合わせてください。"
  intro h a b hab
  Hint "同値な元は等しいという仮定を適用します。"
  Hint (hidden := true) "入力例：`apply h a b`。変数名は画面に合わせてください。"
  apply h a b
  Hint "Quotient.exact で商型の等号から同値性を得ます。"
  Hint (hidden := true) "入力例：`exact Quotient.exact hab`。変数名は画面に合わせてください。"
  exact Quotient.exact hab

NewTheorem TextII.noMod4To3

Conclusion "商写像は常に全射なので、この条件は全単射性も特徴付けます。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値関係の両方向を証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 商写像の単射性と同値な二元を仮定します。 Lean：`intro hi a b hab`\n3. 結論を導く定理の前提を新たな目標とする。 単射性を利用して商型の等号に帰着します。 Lean：`apply hi`\n4. 得られた証明を現在の結論に適用する。 Quotient.sound で同値性を等号へ変換します。 Lean：`exact Quotient.sound hab`\n5. 仮定を置くか、任意の対象を固定する。 逆方向の仮定と単射性の証明に必要な二元を導入します。 Lean：`intro h a b hab`\n6. 結論を導く定理の前提を新たな目標とする。 同値な元は等しいという仮定を適用します。 Lean：`apply h a b`\n7. 得られた証明を現在の結論に適用する。 Quotient.exact で商型の等号から同値性を得ます。 Lean：`exact Quotient.exact hab`"
