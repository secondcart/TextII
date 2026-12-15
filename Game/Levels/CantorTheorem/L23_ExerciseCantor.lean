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
  exact TextII.cantorNoEquiv Bool


Conclusion "演習21.2(1)-B：Cantorの定理による証明を確認しました。"
