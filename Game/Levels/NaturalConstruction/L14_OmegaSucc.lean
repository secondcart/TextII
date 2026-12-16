import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 14
Title "ω は後者について閉じている"

Introduction "ω は後者について閉じている。仮定と証明目標を確認しましょう。"

/-- ω は後者について閉じている。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  Hint "全候補に後者が属することを示します。"
  Hint (hidden := true) "入力例：`apply (TextII.memOmega z s I (s x)).mpr`。変数名は画面に合わせてください。"
  apply (TextII.memOmega z s I (s x)).mpr
  Hint "任意の帰納的部分集合を取ります。"
  Hint (hidden := true) "入力例：`intro J hJI hJ`。変数名は画面に合わせてください。"
  intro J hJI hJ
  Hint (strict := true) "共通部分の元は J にも属します。"
  Hint (hidden := true) "入力例：`have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ`。変数名は画面に合わせてください。"
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  Hint "J の帰納性を利用します。"
  Hint (hidden := true) "入力例：`exact hJ.2 x hxJ`。変数名は画面に合わせてください。"
  exact hJ.2 x hxJ

NewTheorem TextII.omegaZero

Conclusion "ω は後者について閉じているを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 全候補に後者が属することを示します。 Lean：`apply (TextII.memOmega z s I (s x)).mpr`\n2. 仮定を置くか、任意の対象を固定する。 任意の帰納的部分集合を取ります。 Lean：`intro J hJI hJ`\n3. 後で利用する中間結果を証明する。 共通部分の元は J にも属します。 Lean：`have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ`\n4. 得られた証明を現在の結論に適用する。 J の帰納性を利用します。 Lean：`exact hJ.2 x hxJ`"
