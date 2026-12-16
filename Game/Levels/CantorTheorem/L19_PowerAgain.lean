import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 19
Title "冪集合をもう一度取ると濃度は増える"

Introduction "冪集合をもう一度取ると濃度は増える。定義と仮定の意味を確認しながら証明しましょう。"

/-- 冪集合をもう一度取ると濃度は増える。 -/
Statement (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  Hint "Cantorの定理で元の型を Set α とします。"
  Hint (hidden := true) "入力例：`exact TextII.cantorStrict (Set α)`。変数名は画面に合わせてください。"
  exact TextII.cantorStrict (Set α)


Conclusion "冪集合をもう一度取ると濃度は増えるを確認しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Cantorの定理で元の型を Set α とします。 Lean：`exact TextII.cantorStrict (Set α)`"
