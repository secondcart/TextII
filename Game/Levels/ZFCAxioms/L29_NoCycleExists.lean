import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 29
Title "二元循環を持つ対象の不存在"

Introduction "二元循環を持つ対象の不存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 二元循環を持つ対象の不存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  Hint "循環する二つの対象が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "二つの証人と連言の証明を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨x, y, hxy⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨x, y, hxy⟩
  Hint "演習23.1(3)の結果に矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.noTwoCycle E hPair hFound x y hxy`。変数名は画面に合わせてください。"
  exact TextII.noTwoCycle E hPair hFound x y hxy

NewTheorem TextII.noTwoCycle

Conclusion "二元循環を持つ対象の不存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 循環する二つの対象が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 二つの証人と連言の証明を取り出します。 Lean：`rcases h with ⟨x, y, hxy⟩`\n3. 得られた証明を現在の結論に適用する。 演習23.1(3)の結果に矛盾します。 Lean：`exact TextII.noTwoCycle E hPair hFound x y hxy`"
