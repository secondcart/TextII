import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 27
Title "一点集合に正則性を使って自己所属を否定する"

Introduction "
もし `x ∈ x` なら、第5問で作った一点集合 `{x}` に第26問を適用すると何が起こりますか。
"

/-- 一点集合に正則性を使って自己所属を否定する。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  Hint "自己所属を仮定し、共通の元を探す準備をしましょう。"
  Hint (hidden := true) "入力例　`intro hxx`"
  intro hxx
  Hint (strict := true) "第5問で、元が `{x}` に限られる集合とその所属条件を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.singletonExists {E} {hPair} {x} with ⟨C, hC⟩`"
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  Hint (strict := true) "`{C}` が空でないと示すため、同値の逆方向に反射律を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hxC : {E} {x} {C} := ({hC} {x}).mpr rfl`"
  have hxC : E x C := (hC x).mpr rfl
  Hint "`{x}` の所属を非空性の証拠として正則性に渡します。"
  Hint (hidden := true) "入力例　`rcases {hFound} {C} ⟨{x}, {hxC}⟩ with ⟨z, hzC, hz⟩`"
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  Hint (strict := true) "`{z}` は `{C}` の元です。一点集合の条件からどの等式を得られますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hzx : {z} = {x} := ({hC} {z}).mp {hzC}`"
  have hzx : z = x := (hC z).mp hzC
  Hint "`{hz}` が具体的にどの対象についての条件か、等式で書き換えましょう。"
  Hint (hidden := true) "入力例　`rw [{hzx}] at {hz}`"
  rw [hzx] at hz
  Hint "最初の仮定と `{hxC}` は、どの対象が共通の元になることを示していますか。"
  Hint (hidden := true) "入力例　`exact {hz} {x} {hxx} {hxC}`"
  exact hz x hxx hxC

NewTheorem TextII.noSelfMembership
DisabledTheorem TextII.noSelfMembership

Conclusion "
### 証明を振り返る
一点集合の元は `x` だけです。正則性から、その `x` は `{x}` と共通の元を持ちません。ところが `x ∈ x` なら `x` が共通の元です。したがって自己所属は起こりません。
"
