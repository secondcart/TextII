import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 17
Title "命題19.3：整数は可算無限"

Introduction "命題19.3：整数は可算無限。各段階で仮定とゴールの対応を確認しましょう。"

/-- 命題19.3：整数は可算無限。 -/
Statement : TextII.CountablyInfinite ℤ := by
  Hint "定義が要求する自然数から整数への全単射を得るために逆写像を選びます。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.intEquiv.symm⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.intEquiv.symm⟩

NewDefinition TextII.intEquiv
NewTheorem TextII.intRankSurj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 定義が要求する自然数から整数への全単射を得るために逆写像を選びます。 Lean：`exact ⟨TextII.intEquiv.symm⟩`"
