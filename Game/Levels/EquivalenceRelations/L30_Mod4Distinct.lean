import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 30
Title "演習11.8-C：四つの同値類は互いに異なる"

Introduction "0以上4未満の異なる代表元の差は-3から3の間の非零整数です。その差は4の倍数にはなりません。"

/-- 演習11.8-C：四つの同値類は互いに異なる。表示された命題を証明してください。 -/
Statement (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  Hint "同値類が等しいと仮定します。"
  intro heq
  Hint "命題11.4(2)の逆方向で合同関係を得ます。"
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  Hint "r-s=4*k を満たす整数を取り出します。"
  rcases hr with ⟨k, hk⟩
  Hint "範囲条件と r≠s を組み合わせると矛盾します。"
  omega


Conclusion "四つの候補が重複していないことを証明しました。"
