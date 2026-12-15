import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 4
Title "逆写像との合成"

Introduction "逆写像との合成。定義と既習の定理を一つずつ使いましょう。"

/-- 逆写像との合成。 -/
Statement (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  Hint "二つの合成を別々に確認します。"
  constructor
  Hint "逆写像を後から適用します。"
  exact TextII.shiftEquiv.symm_apply_apply n
  Hint "逆写像を先に適用します。"
  exact TextII.shiftEquiv.apply_symm_apply n

NewTheorem TextII.shiftBijective

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
