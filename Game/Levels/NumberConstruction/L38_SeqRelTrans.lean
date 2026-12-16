import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 38
Title "Cauchy列の関係：推移性"

Introduction "Cauchy列の関係：推移性。定義と既習の定理を一つずつ使いましょう。"

/-- Cauchy列の関係：推移性。 -/
Statement (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  Hint "正の誤差を取ります。"
  Hint (hidden := true) "入力例：`intro ε hε`。変数名は画面に合わせてください。"
  intro ε hε
  Hint (strict := true) "半分も正です。"
  Hint (hidden := true) "入力例：`have hh : 0 < ε / 2 := by linarith`。変数名は画面に合わせてください。"
  have hh : 0 < ε / 2 := by linarith
  Hint "第一の同値性を半分の誤差で使います。"
  Hint (hidden := true) "入力例：`rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩`。変数名は画面に合わせてください。"
  rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩
  Hint "第二の同値性も同様に使います。"
  Hint (hidden := true) "入力例：`rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩`。変数名は画面に合わせてください。"
  rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩
  Hint "両方を満たす最大の添字を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨max N₁ N₂, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨max N₁ N₂, ?_⟩
  Hint "十分先の項を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint (strict := true) "第一の評価を得ます。"
  Hint (hidden := true) "入力例：`have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)`。変数名は画面に合わせてください。"
  have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)
  Hint (strict := true) "第二の評価を得ます。"
  Hint (hidden := true) "入力例：`have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)`。変数名は画面に合わせてください。"
  have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)
  Hint "二つの誤差を足します。"
  Hint (hidden := true) "入力例：`exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb`。変数名は画面に合わせてください。"
  exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb

NewTheorem TextII.halfErrorBound

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 正の誤差を取ります。 Lean：`intro ε hε`\n2. 後で利用する中間結果を証明する。 半分も正です。 Lean：`have hh : 0 < ε / 2 := by linarith`\n3. 仮定を分解し、必要な証人や条件を取り出す。 第一の同値性を半分の誤差で使います。 Lean：`rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩`\n4. 仮定を分解し、必要な証人や条件を取り出す。 第二の同値性も同様に使います。 Lean：`rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩`\n5. 現在のゴールに対応する証明操作を行う。 両方を満たす最大の添字を選びます。 Lean：`refine ⟨max N₁ N₂, ?_⟩`\n6. 仮定を置くか、任意の対象を固定する。 十分先の項を取ります。 Lean：`intro n hn`\n7. 後で利用する中間結果を証明する。 第一の評価を得ます。 Lean：`have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)`\n8. 後で利用する中間結果を証明する。 第二の評価を得ます。 Lean：`have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)`\n9. 得られた証明を現在の結論に適用する。 二つの誤差を足します。 Lean：`exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb`"
