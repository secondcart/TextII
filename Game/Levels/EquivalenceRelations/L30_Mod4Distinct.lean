import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 30
Title "四つの同値類は互いに異なる"

Introduction "
第29問では候補が四つあれば足りることを示しました。今度はその四つがすべて異なることを示します。代表元の範囲から、二つの代表元の差をどこまで絞れますか。
"

/-- 四つの同値類は互いに異なる。 -/
Statement (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  Hint "同値類が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro heq`"
  intro heq
  Hint (strict := true) "同値と同値類の一致を結ぶ補題の逆方向で合同関係を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.modRel 4 {r} {s} := (TextII.classEqIff (TextII.modRelEquiv 4) {r} {s}).mpr {heq}`"
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  Hint "{r}-{s}=4*k を満たす整数を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hr} with ⟨k, hk⟩`"
  rcases hr with ⟨k, hk⟩
  Hint "範囲条件と {r}≠{s} を組み合わせると矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
0 以上 4 未満の二つの整数の差は −3 以上 3 以下です。もし類が等しければ差は 4 の倍数ですが、この範囲の 4 の倍数は 0 だけです。代表元が等しくなるので仮定に反します。

### 紙で考える課題
`0 ≤ r < 4` と `0 ≤ s < 4` を両方とも外すと、異なる整数 r, s は必ず異なる同値類を表すでしょうか。反例を一組挙げ、法 4 での合同と同値類の等号を結び付けて説明してください。
"
