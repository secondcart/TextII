import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 44
Title "異なる定数列は同値でない"

Introduction "
第43問のような一致は、値が異なる二つの定数列でも起こりますか。二列の距離と全く同じ大きさを誤差に指定したらどうなるか考えましょう。
"

/-- 異なる定数列は同値でない。 -/
Statement (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  Hint "二つの定数列が同値だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "異なる定数を引いた差が 0 ではないことを使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : {q} - {r} ≠ 0 := sub_ne_zero.mpr {hne}`"
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  Hint (strict := true) "誤差に指定するため、差の絶対値が正であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < |{q} - {r}| := abs_pos.mpr {hd}`"
  have hp : 0 < |q - r| := abs_pos.mpr hd
  Hint (strict := true) "仮定にその距離自体を渡し、どこから先で条件が成立するかを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} |{q} - {r}| {hp} with ⟨N, hN⟩`"
  rcases h |q - r| hp with ⟨N, hN⟩
  Hint (strict := true) "開始番号自身も条件の範囲です。その項で不等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {hN} {N} (le_refl {N})`"
  have he := hN N (le_refl N)
  Hint "二つの定数列の組を仮定の中で開き、各項をもとの定数で読めるようにします。"
  Hint (hidden := true) "入力例　`unfold TextII.constSeq at {he}`"
  unfold TextII.constSeq at he
  Hint "得られた不等式は同じ数どうしの厳密な不等式です。`lt_irrefl` と組み合わせます。"
  Hint (hidden := true) "入力例　`exact (lt_irrefl _) {he}`"
  exact (lt_irrefl _) he

NewTheorem TextII.nearOneSame lt_irrefl

Conclusion "
### 紙の証明
定数 q と r が異なれば、距離 d = |q − r| は正です。二列が同値なら、誤差を d に取ると、ある番号以降の距離は d 未満です。しかしどの項でも距離は d なので、d < d となり矛盾します。

### 紙で考える課題
第42問とは反対側から近づく数列 aₙ = 1 − 1/(n + 1) を考えます。Cauchy 条件を確かめ、定数列 1 と同じ実数を表すことを示しましょう。小数の 0.999… = 1 と共通する点は何ですか。異なる定数列との違いも説明してください。
"
