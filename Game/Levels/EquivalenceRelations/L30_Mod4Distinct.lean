import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 30
Title "演習11.8-C：四つの同値類は互いに異なる"

Introduction "0以上4未満の異なる代表元の差は-3から3の間の非零整数です。その差は4の倍数にはなりません。"

/-- 演習11.8-C：四つの同値類は互いに異なる。表示された命題を証明してください。 -/
Statement (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  Hint "同値類が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro heq`。変数名は画面に合わせてください。"
  intro heq
  Hint (strict := true) "命題11.4(2)の逆方向で合同関係を得ます。"
  Hint (hidden := true) "入力例：`have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq`。変数名は画面に合わせてください。"
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  Hint "r-s=4*k を満たす整数を取り出します。"
  Hint (hidden := true) "入力例：`rcases hr with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hr with ⟨k, hk⟩
  Hint "範囲条件と r≠s を組み合わせると矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "四つの候補が重複していないことを証明しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 同値類が等しいと仮定します。 Lean：`intro heq`\n2. 後で利用する中間結果を証明する。 命題11.4(2)の逆方向で合同関係を得ます。 Lean：`have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq`\n3. 仮定を分解し、必要な証人や条件を取り出す。 r-s=4*k を満たす整数を取り出します。 Lean：`rcases hr with ⟨k, hk⟩`\n4. 整数・自然数の線形算術を確認する。 範囲条件と r≠s を組み合わせると矛盾します。 Lean：`omega`"
