import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 38
Title "Cauchy 列の関係：推移性"

Introduction "
第37問を数列に使うと、二つの評価が始まる番号は別々に出てきます。どこから先なら同じ項に両方の評価を使えますか。
"

/-- Cauchy 列の関係：推移性。 -/
Statement (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  Hint "両端の二列に対して求められた誤差を受け取ります。"
  Hint (hidden := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "二つの同値性に渡すため、半分の誤差も正であることを確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`have hh : 0 < {ε} / 2 := by linarith`"
  have hh : 0 < ε / 2 := by linarith
  Hint (strict := true) "一組目の距離を半分の誤差で抑えられる開始番号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hqr} ({ε} / 2) {hh} with ⟨N₁, h₁⟩`"
  rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩
  Hint (strict := true) "二組目にも同じ誤差を指定し、別の開始番号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hrs} ({ε} / 2) {hh} with ⟨N₂, h₂⟩`"
  rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩
  Hint "二つの開始番号の両方以上になる自然数を選びましょう。"
  Hint (hidden := true) "入力例　`refine ⟨max {N₁} {N₂}, ?_⟩`"
  refine ⟨max N₁ N₂, ?_⟩
  Hint "共通の開始番号以降の任意の番号を取ります。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "最初の開始番号は二数の最大値以下です。推移性で一組目の評価を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have ha := {h₁} {n} (le_trans (le_max_left {N₁} {N₂}) {hn})`"
  have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)
  Hint (strict := true) "二番目の開始番号についても右側から最大値との関係を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := {h₂} {n} (le_trans (le_max_right {N₁} {N₂}) {hn})`"
  have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)
  Hint "第37問に三つの項と二つの距離の評価を渡し、両端を比べます。"
  Hint (hidden := true) "入力例　`exact TextII.halfErrorBound ({q}.val {n}) ({r}.val {n}) ({s}.val {n}) {ε} {ha} {hb}`"
  exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb

NewTheorem TextII.halfErrorBound

Conclusion "
### 証明を振り返る
各組で距離を ε/2 未満にできる番号を N₁、N₂ とします。大きいほうの番号以降では両方の評価が使えるので、第37問から両端の距離は ε 未満です。これで推移性が示せました。
"
