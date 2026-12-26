import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 5
Title "対の公理から一点集合を作る"

Introduction "
第4問では対の二つの候補が異なるとは限りませんでした。この自由を使って、ちょうど `a` だけを元に持つ対象を作れますか。
"

/-- 対の公理から一点集合を作る。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  Hint (strict := true) "対に余計な元が入らないように、二つの引数をどう選びますか。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPair} {a} {a} with ⟨C, hC⟩`"
  rcases hPair a a with ⟨C, hC⟩
  Hint "対 `{C}` を一点集合の候補とします。"
  Hint (hidden := true) "入力例　`refine ⟨{C}, ?_⟩`"
  refine ⟨C, ?_⟩
  Hint "任意の対象を一つ固定します。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "所属から等号へ進む向きと、その逆向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "`{C}` への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "`{hC}` の順方向で得られる選言を二つの場合に分けてください。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hC} {x}).mp {hx} with h1 | h2`"
  rcases (hC x).mp hx with h1 | h2
  Hint "この枝で得た等式 `{h1}` の両辺をゴールと見比べましょう。"
  Hint (hidden := true) "入力例　`exact {h1}`"
  exact h1
  -- 第7手と共通のヒント（変数名はゴールに合わせて表示）
  exact h2
  Hint "逆向きでは、調べる対象が `{a}` に等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "二つの候補のどちらに当たっても十分です。左側に等式を入れてみましょう。"
  Hint (hidden := true) "入力例　`exact ({hC} {x}).mpr (Or.inl {hx})`"
  exact (hC x).mpr (Or.inl hx)

NewTheorem TextII.singletonExists
DisabledTheorem TextII.singletonExists

Conclusion "
### 紙の証明
対の公理で二つの候補をともに `a` とします。得た `C` に `x` が属すれば、`x = a` または `x = a` です。どちらの場合も `x = a` を得ます。逆に `x = a` なら左の候補に当たるので `x ∈ C` です。したがって `C` は求める一点集合です。
"
