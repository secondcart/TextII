import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 32
Title "発展：冪集合から元の集合への単射は存在しない"

Introduction "すべての部分集合を元として重複なく符号化できると、すべての部分集合を復号できる全射が存在してしまいます。これは普遍集合の不存在に対応する型理論上の補足です。"

/-- 発展：冪集合から元の集合への単射は存在しない。 -/
Statement {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  Hint "符号化 i が単射だと仮定します。"
  Hint (hidden := true) "入力例：`intro hi`。変数名は画面に合わせてください。"
  intro hi
  Hint (strict := true) "単射から復号写像の全射性を導きます。"
  Hint (hidden := true) "入力例：`have hs := TextII.cantorDecodeSurj i hi`。変数名は画面に合わせてください。"
  have hs := TextII.cantorDecodeSurj i hi
  Hint "しかし、元の型から冪集合への全射は存在しません。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNoSurj (TextII.cantorDecode i) hs`。変数名は画面に合わせてください。"
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

NewTheorem TextII.cantorDecodeSurj

Conclusion "発展：冪集合から元の集合への単射は存在しないを確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 符号化 i が単射だと仮定します。 Lean：`intro hi`\n2. 後で利用する中間結果を証明する。 単射から復号写像の全射性を導きます。 Lean：`have hs := TextII.cantorDecodeSurj i hi`\n3. 得られた証明を現在の結論に適用する。 しかし、元の型から冪集合への全射は存在しません。 Lean：`exact TextII.cantorNoSurj (TextII.cantorDecode i) hs`"
