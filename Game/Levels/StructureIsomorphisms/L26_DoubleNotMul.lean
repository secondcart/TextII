import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 26
Title "2 倍する写像は乗法を保たない"

Introduction "
同じ 2 倍の写像で、和を積に替えても第22問のような等式が成り立つでしょうか。

ここでは偶数の値を `.val` で取り出し、乗法の保存を整数の等式で表しています。
"

/-- 2 倍する写像は乗法を保たない。 -/
Statement : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  Hint "すべての組で積を保つと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "積を先に取る場合と後に取る場合の違いが分かる二数を選びましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {h} 1 1`"
  have he := h 1 1
  Hint "各出力の値を 2 倍の式に直して比べます。"
  Hint (hidden := true) "入力例　`change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at {he}`"
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  Hint "両辺を計算し、等式から矛盾を導きましょう。"
  Hint (hidden := true) "入力例　`norm_num at {he}`"
  norm_num at he

NewTheorem TextII.evenAddIsoMap

Conclusion "
### 紙の証明
例えば両方の入力を 1 にします。積を 2 倍すると 2 ですが、各入力を 2 倍してから掛けると 4 です。これで 2 倍の写像は乗法を保たないと分かります。他の全単射の可能性はまだ残っています。
"
