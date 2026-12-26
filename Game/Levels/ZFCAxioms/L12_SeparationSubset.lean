import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 12
Title "分出で得た対象と元の集合の包含"

Introduction "
第11問の条件を抽象的な所属関係 `E` で書くと、条件を満たす対象 `B` の存在はどこから得られるでしょうか。

ここでは述語 `P` 一つについて分出を `hSep` として仮定します。ZFC の分出公理図式を学ぶための表現です。
"

/-- 分出で得た対象と元の集合の包含。 -/
Statement {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  Hint (strict := true) "`{hSep}` に調べる範囲を渡し、結果とその所属条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hSep} {A} with ⟨B, hB⟩`"
  rcases hSep A with ⟨B, hB⟩
  Hint "`{B}` とその所属条件を使い、包含だけを残しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{B}, ?_, {hB}⟩`"
  refine ⟨B, ?_, hB⟩
  Hint "包含を証明するために、分出後の集合の元とその所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "`{hB}` の順方向で得る連言のうち、どちらが範囲への所属ですか。"
  Hint (hidden := true) "入力例　`exact (({hB} {x}).mp {hx}).1`"
  exact ((hB x).mp hx).1

NewDefinition TextII.SeparationFor

NewTheorem TextII.separationSubset
DisabledTheorem TextII.separationSubset

Conclusion "
### 証明を振り返る
分出の仮定で `B` を得ました。`x ∈ B` には `x ∈ A` と `P x` の両方が必要なので、条件をどのように選んでも `B ⊆ A` です。
"
