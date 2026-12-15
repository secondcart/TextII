import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 29
Title "二元循環を持つ対象の不存在"

Introduction "二元循環を持つ対象の不存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 二元循環を持つ対象の不存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  Hint "循環する二つの対象が存在すると仮定します。"
  intro h
  Hint "二つの証人と連言の証明を取り出します。"
  rcases h with ⟨x, y, hxy⟩
  Hint "演習23.1(3)の結果に矛盾します。"
  exact TextII.noTwoCycle E hPair hFound x y hxy

NewTheorem TextII.noTwoCycle

Conclusion "二元循環を持つ対象の不存在を証明できました。"
