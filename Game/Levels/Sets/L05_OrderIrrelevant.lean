import Game.Topics.Sets

World "Sets"
Level 5
Title "外延性：要素の順序は関係ない"

Introduction "
集合の等号は要素が一致することを意味します。`ext x` は任意の整数 x の所属条件が同値であるというゴールに変えます。選言は右結合です。
"

/-- 外延性：要素の順序は関係ない。表示された命題を証明してください。 -/
Statement : ({1, 2, 3} : Set ℤ) = {3, 2, 1} := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属の同値に帰着します。"
  ext x
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]` で両側の所属を選言にします。"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値を二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向です。`intro h` で左辺を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with h1 | h2 | h3` で三つの場合に分けます。"
  rcases h with h1 | h2 | h3
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "1 は右辺の最後です。`exact Or.inr (Or.inr {h1})`。"
  exact Or.inr (Or.inr h1)
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "2 は右辺の中央です。`exact Or.inr (Or.inl {h2})`。"
  exact Or.inr (Or.inl h2)
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "3 は右辺の最初です。`exact Or.inl {h3}`。"
  exact Or.inl h3
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with h3 | h2 | h1` で右辺を分けます。"
  rcases h with h3 | h2 | h1
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "3 は元の左辺の最後です。`exact Or.inr (Or.inr {h3})`。"
  exact Or.inr (Or.inr h3)
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "2 は中央です。`exact Or.inr (Or.inl {h2})`。"
  exact Or.inr (Or.inl h2)
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "1 は最初です。`exact Or.inl {h1}`。"
  exact Or.inl h1

NewTactic ext
NewTheorem Set.mem_insert_iff Set.mem_singleton_iff Or.inl Or.inr Set.ext

Conclusion "
順序を入れ替えても所属条件は同値です。`Or.inl` は左の証明から選言を、`Or.inr` は右の証明から選言を構成します。
"
