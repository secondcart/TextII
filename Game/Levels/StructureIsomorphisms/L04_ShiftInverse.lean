import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 4
Title "逆写像との合成"

Introduction "逆写像との合成。定義と既習の定理を一つずつ使いましょう。"

/-- 逆写像との合成。 -/
Statement (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  Hint "二つの合成を別々に確認します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "逆写像を後から適用します。"
  Hint (hidden := true) "入力例：`exact TextII.shiftEquiv.symm_apply_apply n`。変数名は画面に合わせてください。"
  exact TextII.shiftEquiv.symm_apply_apply n
  Hint "逆写像を先に適用します。"
  Hint (hidden := true) "入力例：`exact TextII.shiftEquiv.apply_symm_apply n`。変数名は画面に合わせてください。"
  exact TextII.shiftEquiv.apply_symm_apply n

NewTheorem TextII.shiftBijective

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二つの合成を別々に確認します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 逆写像を後から適用します。 Lean：`exact TextII.shiftEquiv.symm_apply_apply n`\n3. 得られた証明を現在の結論に適用する。 逆写像を先に適用します。 Lean：`exact TextII.shiftEquiv.apply_symm_apply n`"
