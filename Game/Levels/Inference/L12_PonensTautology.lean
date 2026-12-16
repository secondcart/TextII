import Game.Topics.Inference

World "Inference"
Level 12
Title "前件肯定を恒真式として表す"

Introduction "
二つの前提 A と A′ から B を導く推論の妥当性は、古典命題論理では (A ∧ A′) → B が恒真であることと対応します。前件肯定そのものを一つの命題として証明しましょう。
"

/-- 前件肯定を恒真式として表す。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (P ∧ (P → Q)) → Q := by
  Hint "二つの前提が成立することを  で仮定します。"
  Hint (hidden := true) "二つの前提が成立することを `intro h` で仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hp, hpq⟩` で前提を分けます。"
  rcases h with ⟨hp, hpq⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "含意に前件の証明を渡します。`exact {hpq} {hp}`。"
  exact hpq hp

Conclusion "
二つの仮定を別々に与える場合と、連言にまとめて仮定する場合は同じ情報を使っています。これは真理値表で確認できる妥当性を形式的な導出として示したものです。
"
