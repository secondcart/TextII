import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 35
Title "Cauchy列の関係：反射性"

Introduction "
同じ列を左右に置くと各項の差は必ず 0 です。どの正の誤差に対しても、最初の番号を共通して使えます。
"

/-- Cauchy列の関係：反射性。 -/
Statement (q : TextII.CauchySeq) : TextII.seqRel q q := by
  Hint (strict := true) "正の誤差を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "添字0を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "同じ数の差と0の絶対値を簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [sub_self, abs_zero]`"
  simp only [sub_self, abs_zero]
  Hint (strict := true) "正の誤差という仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hε}`"
  exact hε

NewDefinition TextII.CauchySeq TextII.seqRel
NewTheorem TextII.constCauchy

Conclusion "
### 紙の証明
任意の正の誤差に対して、初めの番号を 0 とする。どの番号でも同じ項を引いた差の絶対値は 0 で、指定された誤差より小さい。よって列は自分自身と同値である。
"
