import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 27
Title "対と正則性から自己所属の不存在"

Introduction "
Russell の逆理には正則性は不要でした。今回は一般の自己所属の不存在を対と正則性の仮定から証明します。
"

/-- 対と正則性から自己所属の不存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  Hint (strict := true) "{x} が自身に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hxx`"
  intro hxx
  Hint (strict := true) "唯一の元が {x} である対象 C を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.singletonExists {E} {hPair} {x} with ⟨C, hC⟩`"
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  Hint (strict := true) "{x} は {C} の元です。途中で使う `{E} {x} {C}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hxC : {E} {x} {C} := ({hC} {x}).mpr rfl`"
  have hxC : E x C := (hC x).mpr rfl
  Hint (strict := true) "{C} は非空なので正則性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hFound} {C} ⟨{x}, {hxC}⟩ with ⟨z, hzC, hz⟩`"
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  Hint (strict := true) "{C} の元 {z} は {x} に等しいと分かります。"
  Hint (hidden := true) (strict := true) "入力例　`have hzx : {z} = {x} := ({hC} {z}).mp {hzC}`"
  have hzx : z = x := (hC z).mp hzC
  Hint (strict := true) "正則性公理から得た条件で、{z} を今特定した元に置き換えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hzx}] at {hz}`"
  rw [hzx] at hz
  Hint (strict := true) "{x} が {x} と {C} の両方に属し矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hz} {x} {hxx} {hxC}`"
  exact hz x hxx hxC

NewTheorem TextII.singletonExists TextII.foundationWitness

Conclusion "
### 証明を振り返る
一点集合 {x} に正則性を使います。x が自分に属すれば、x と {x} は共通の元 x を持ってしまい、正則性に反します。
"
