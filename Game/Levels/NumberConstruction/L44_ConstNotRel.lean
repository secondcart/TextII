import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 44
Title "異なる定数列は同値でない"

Introduction "
数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

途中で `q - r ≠ 0` が分かると、どの条件に使えるでしょうか。
"

/-- 異なる定数列は同値でない。 -/
Statement (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  Hint (strict := true) "同値と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "差が0でないことを示します。途中で使う `{q} - {r} ≠ 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : {q} - {r} ≠ 0 := sub_ne_zero.mpr {hne}`"
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  Hint (strict := true) "絶対値は正です。途中で使う `0 < |{q} - {r}|` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < |{q} - {r}| := abs_pos.mpr {hd}`"
  have hp : 0 < |q - r| := abs_pos.mpr hd
  Hint (strict := true) "その絶対値を誤差として指定します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} |{q} - {r}| {hp} with ⟨N, hN⟩`"
  rcases h |q - r| hp with ⟨N, hN⟩
  Hint (strict := true) "添字 {N} で評価します。途中で使う `|↑(TextII.constSeq {q}) {N} - ↑(TextII.constSeq {r}) {N}| < |{q} - {r}|` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {hN} {N} (le_refl {N})`"
  have he := hN N (le_refl N)
  Hint (strict := true) "厳密な大小関係の反射性の否定に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact (lt_irrefl _) {he}`"
  exact (lt_irrefl _) he

NewTheorem TextII.nearOneSame lt_irrefl

Conclusion "
### 紙の証明
q ≠ r なら距離 ｜q−r｜ は正である。これを許容誤差に取る。二つの定数列が同値なら十分先では距離がこの誤差より小さいはずだが、どの項でも距離は許容誤差そのものなので矛盾する。
"
