import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 31
Title "例17.7：正の偶数への写像は全射"

Introduction "正の偶数の定義から証人を選び、二重の部分型の等号を二回 Subtype.ext で展開します。"

/-- 例17.7：正の偶数への写像は全射。 -/
Statement : Function.Surjective TextII.doubleToEvens := by
  Hint "任意の正の偶数 y を取ります。"
  intro y
  Hint "所属証明から二倍する前の正の自然数を取り出します。"
  rcases y.property with ⟨n, hn⟩
  Hint "n を証人に選びます。"
  refine ⟨n, ?_⟩
  Hint "正の偶数としての等号を正の自然数の等号に帰着します。"
  apply Subtype.ext
  Hint "正の自然数としての等号を自然数の等号に帰着します。"
  apply Subtype.ext
  Hint "値の定義を展開します。"
  change 2 * n.val = y.val.val
  Hint "hn の向きを逆にします。"
  exact hn.symm

NewTheorem TextII.doubleEvensInjective

Conclusion "正の偶数のすべてに到達します。"
