import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 26
Title "2倍する写像は乗法を保たない"

Introduction "
2 倍してから掛ける場合と、掛けてから 2 倍する場合とで、係数 2 は何回現れるでしょうか。
"

/-- 2倍する写像は乗法を保たない。 -/
Statement : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  Hint (strict := true) "乗法を保つと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "1と1を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {h} 1 1`"
  have he := h 1 1
  Hint (strict := true) "2倍の定義を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at {he}`"
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  Hint (strict := true) "2と4の等号は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {he}`"
  norm_num at he

NewTheorem TextII.evenAddIsoMap

Conclusion "
### 紙の証明
入力をともに 1 に選ぶ。積を取ってから 2 倍すると 2 になるが、それぞれを 2 倍してから積を取ると 4 になる。この一組で等式が成立しないので乗法は保存されない。
"
