import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 6
Title "対の和集合から所属先を読み取る"

Introduction "
`C = {A, B}` の元の中身を集めた `S = ⋃ C` を考えます。`x ∈ S` なら、`x` はどこから来たのでしょうか。

`hC` と `hS` はそれぞれ対と和集合の所属条件です。まず、この二条件だけを使います。
"

/-- 対の和集合から所属先を読み取る。 -/
Statement {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  Hint "`{hS}` の順方向で、`{x}` を含む集合と二つの所属を取り出します。"
  Hint (hidden := true) "入力例　`rcases ({hS} {x}).mp {hx} with ⟨D, hDC, hxD⟩`"
  rcases (hS x).mp hx with ⟨D, hDC, hxD⟩
  Hint (strict := true) "`{hC}` で `{D}` の候補を絞り、場合を分けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hC} {D}).mp {hDC} with hDA | hDB`"
  rcases (hC D).mp hDC with hDA | hDB
  Hint "最初の候補に対応する選言の左を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "`{hxD}` の所属先を `{hDA}` で書き換えましょう。"
  Hint (hidden := true) "入力例　`rw [{hDA}] at {hxD}`"
  rw [hDA] at hxD
  Hint "いま書き換えた `{hxD}` を使います。"
  Hint (hidden := true) "入力例　`exact {hxD}`"
  exact hxD
  Hint "もう一方の候補に対応する選言の右を選びます。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "今度の等式 `{hDB}` で `{hxD}` の所属先を直します。"
  Hint (hidden := true) "入力例　`rw [{hDB}] at {hxD}`"
  rw [hDB] at hxD
  Hint "書き換え後の所属はどの仮定にありますか。"
  Hint (hidden := true) "入力例　`exact {hxD}`"
  exact hxD

NewTheorem TextII.binaryUnionForward
DisabledTheorem TextII.binaryUnionForward

Conclusion "
### 証明を振り返る
`x ∈ S` なら、`C` のある元 `D` に `x` が属します。`D` は `A` か `B` なので、どちらの場合も `x ∈ A ∨ x ∈ B` が得られます。
"
