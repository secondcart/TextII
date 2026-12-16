import Game.Topics.Bijections

World "Bijections"
Level 15
Title "単射性を使って左逆写像を得る"

Introduction "全射性で選んだ入力が元の入力と一致することを、単射性を使って示します。"

/-- 単射性を使って左逆写像を得る。 -/
Statement {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  Hint "単射性を使い、入力の等号を出力の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply hi`。変数名は画面に合わせてください。"
  apply hi
  Hint "前問の右逆の等式を出力 f x に適用します。"
  Hint (hidden := true) "入力例：`exact TextII.inverseRight f hs (f x)`。変数名は画面に合わせてください。"
  exact TextII.inverseRight f hs (f x)

NewTheorem TextII.inverseRight

Conclusion "全単射なら同じ逆向きの写像が左逆写像にもなります。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 単射性を使い、入力の等号を出力の等号に帰着します。 Lean：`apply hi`\n2. 得られた証明を現在の結論に適用する。 前問の右逆の等式を出力 f x に適用します。 Lean：`exact TextII.inverseRight f hs (f x)`"
