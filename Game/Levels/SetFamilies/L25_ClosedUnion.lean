import Game.Topics.SetFamilies

World "SetFamilies"
Level 25
Title "閉区間の和集合は実数全体"

Introduction "
A_n = [-n,n] の和集合は実数全体です。任意の実数 x を取り、Archimedes性で |x| より大きい正の添字を選びます。
"

/-- 閉区間の和集合は実数全体。 -/
Statement : (⋃ n, TextII.closedFamily n) = (Set.univ : Set ℝ) := by
  Hint (strict := true) "任意の実数が、原点を中心としたどれかの閉区間に入るか調べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "和集合に入る条件を、自分を含む区間の添字が存在するという形に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iUnion]`"
  rw [Set.mem_iUnion]
  Hint (strict := true) "和集合から全体集合へ進む向きと、任意の実数を覆う向きに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず、どれかの閉区間に入ると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "実数は無条件に全体集合に入るので、区間の情報は使わずに済みます。"
  Hint (hidden := true) (strict := true) "入力例　`exact True.intro`"
  exact True.intro
  Hint (strict := true) "逆に全体集合の元から出発します。実数の大きさには制限がありません。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "正でも負でも同じように覆えるよう、絶対値を超える正の添字を一つ選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.existsPositiveIndexGt |{x}| with ⟨n, hn⟩`"
  rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩
  Hint (strict := true) "いま選んだ添字を、求める閉区間の番号として渡します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint (strict := true) "閉区間に入る条件を、負の端点と正の端点による二つの評価に直します。"
  Hint (hidden := true) (strict := true) "入力例　`change -({n}.val : ℝ) ≤ {x} ∧ {x} ≤ ({n}.val : ℝ)`"
  change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)
  Hint (strict := true) "絶対値が添字未満という条件を、左右から挟む二つの厳密な不等式に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := abs_lt.mp {hn}`"
  have hb := abs_lt.mp hn
  Hint (strict := true) "二つの端点に対して、まず下側、次に上側を示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "下側の厳密な不等式を、等号も許す条件に弱めます。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_of_lt {hb}.1`"
  exact le_of_lt hb.1
  Hint (strict := true) "同じように上側の不等式を弱めれば、閉区間への所属がそろいます。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_of_lt {hb}.2`"
  exact le_of_lt hb.2

NewDefinition Set.Icc TextII.closedFamily
NewTheorem TextII.relativeComplInter

Conclusion "
### 紙の証明
任意の実数 x に対し、｜x｜ より大きい正の自然数 n が存在します。すると −n ≤ x ≤ n なので、x は第 n 番目の閉区間に属します。したがって和集合は実数全体です。
"
