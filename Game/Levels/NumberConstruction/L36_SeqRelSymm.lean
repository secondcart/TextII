import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 36
Title "Cauchy列の関係：対称性"

Introduction "Cauchy列の関係：対称性。定義と既習の定理を一つずつ使いましょう。"

/-- Cauchy列の関係：対称性。 -/
Statement (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  Hint "正の誤差を取ります。"
  Hint (hidden := true) "入力例：`intro ε hε`。変数名は画面に合わせてください。"
  intro ε hε
  Hint "仮定から添字を得ます。"
  Hint (hidden := true) "入力例：`rcases h ε hε with ⟨N, hN⟩`。変数名は画面に合わせてください。"
  rcases h ε hε with ⟨N, hN⟩
  Hint "同じ添字を使います。"
  Hint (hidden := true) "入力例：`refine ⟨N, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨N, ?_⟩
  Hint "任意の十分先の添字を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint "差の絶対値は順序を交換しても同じです。"
  Hint (hidden := true) "入力例：`rw [abs_sub_comm (r.val n) (q.val n)]`。変数名は画面に合わせてください。"
  rw [abs_sub_comm (r.val n) (q.val n)]
  Hint "仮定の評価を使います。"
  Hint (hidden := true) "入力例：`exact hN n hn`。変数名は画面に合わせてください。"
  exact hN n hn

NewTheorem TextII.seqRelRefl abs_sub_comm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 正の誤差を取ります。 Lean：`intro ε hε`\n2. 仮定を分解し、必要な証人や条件を取り出す。 仮定から添字を得ます。 Lean：`rcases h ε hε with ⟨N, hN⟩`\n3. 現在のゴールに対応する証明操作を行う。 同じ添字を使います。 Lean：`refine ⟨N, ?_⟩`\n4. 仮定を置くか、任意の対象を固定する。 任意の十分先の添字を取ります。 Lean：`intro n hn`\n5. 等式または同値を用いて書き換える。 差の絶対値は順序を交換しても同じです。 Lean：`rw [abs_sub_comm (r.val n) (q.val n)]`\n6. 得られた証明を現在の結論に適用する。 仮定の評価を使います。 Lean：`exact hN n hn`"
