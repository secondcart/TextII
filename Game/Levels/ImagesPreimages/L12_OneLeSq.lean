import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 12
Title "半直線の逆像を二つの範囲に分ける"

Introduction "
今度は出力の範囲を半直線 `Set.Ici (r ^ 2)`、つまり [r², ∞) と指定します。その逆像を求めるには、第9・10問のどちらを使いますか。原点の左右に分けて考えましょう。
"

/-- 半直線の逆像を二つの範囲に分ける。 -/
Statement (r : ℝ) (hr : 0 ≤ r) : TextII.squareMap ⁻¹' Set.Ici (r ^ 2) = {x | x ≤ -r} ∪ Set.Ici r := by
  Hint "集合の外延性で、入力ごとの所属条件を比べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "半直線では端点を含めます。右辺の和集合を選言に直しましょう。"
  Hint (hidden := true) "入力例　`change {r} ^ 2 ≤ {x} ^ 2 ↔ {x} ≤ -{r} ∨ {r} ≤ {x}`"
  change r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x
  Hint "平方の下界を二つの範囲で表した同値を使いましょう。"
  Hint (hidden := true) "入力例　`exact TextII.boundLeSq {x} {r} {hr}`"
  exact TextII.boundLeSq x r hr

NewTheorem TextII.squareImageSubset

Conclusion "
### 証明を振り返る
入力の条件は r² ≤ x² です。第10問の同値で、左の半直線か右の半直線に入ることに直せます。順方向では第10問を通じて排中律を使います。r = 0 でも結論は成り立ち、二つの半直線は原点で重なります。
"
