import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 33
Title "総仕上げ：逆方向のEmbeddingも存在しない"

Introduction "総仕上げ：逆方向のEmbeddingも存在しない。定義と仮定の意味を確認しながら証明しましょう。"

/-- 総仕上げ：逆方向のEmbeddingも存在しない。 -/
Statement (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  Hint "逆方向の単射を備えた写像が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "Embedding e を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "その単射性が前問の結論に矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNoReverseInj e e.injective`。変数名は画面に合わせてください。"
  exact TextII.cantorNoReverseInj e e.injective

NewTheorem TextII.cantorNoReverseInj TextII.cantorNoReverseEmbedding

Conclusion "第IV部の総仕上げです。次は素朴な集合論の限界とRussellの逆理を学びます。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 逆方向の単射を備えた写像が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 Embedding e を取り出します。 Lean：`rcases h with ⟨e⟩`\n3. 得られた証明を現在の結論に適用する。 その単射性が前問の結論に矛盾します。 Lean：`exact TextII.cantorNoReverseInj e e.injective`"
