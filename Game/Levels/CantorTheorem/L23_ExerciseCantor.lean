import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 23
Title "演習21.2(1)-B：Cantorの定理による証明"

Introduction "演習21.2(1)-B：Cantorの定理による証明。定義と仮定の意味を確認しながら証明しましょう。"

/-- 演習21.2(1)-B：Cantorの定理による証明。 -/
Statement : ¬ Nonempty (Bool ≃ Set Bool) := by
  Hint "全単射の不存在を Bool に特殊化します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNoEquiv Bool`。変数名は画面に合わせてください。"
  exact TextII.cantorNoEquiv Bool


Conclusion "演習21.2(1)-B：Cantorの定理による証明を確認しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 全単射の不存在を Bool に特殊化します。 Lean：`exact TextII.cantorNoEquiv Bool`"
