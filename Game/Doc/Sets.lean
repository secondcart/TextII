import Game.Topics.Inference
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Ext

/-- 集合の等号を任意の元の所属条件の同値に変換できます。 -/
TacticDoc ext
/-- 等号で変数を置き換え、関連する仮定とゴールを整理します。 -/
TacticDoc subst
/-- 要素を追加した集合への所属は、追加した要素との等号または元の集合への所属です。 -/
TheoremDoc Set.mem_insert_iff as "Set.mem_insert_iff"
/-- 一点集合への所属は唯一の要素との等号に同値です。 -/
TheoremDoc Set.mem_singleton_iff as "Set.mem_singleton_iff"
/-- 左側の証明から選言を構成します。 -/
TheoremDoc Or.inl as "Or.inl"
/-- 右側の証明から選言を構成します。 -/
TheoremDoc Or.inr as "Or.inr"
/-- 選言の結合律です。 -/
TheoremDoc or_assoc as "or_assoc"
/-- 同じ命題の選言は元の命題と同値です。 -/
TheoremDoc or_self as "or_self"
/-- 双方向の包含から集合の等号を得ます。 -/
TheoremDoc Set.Subset.antisymm as "Set.Subset.antisymm"
/-- 線形順序において a > b でないなら a ≤ b です。 -/
TheoremDoc le_of_not_gt as "le_of_not_gt"
/-- 二つの正の数の積は正です。 -/
TheoremDoc mul_pos as "mul_pos"
/-- 差が正であることと対応する狭義不等式の同値です。 -/
TheoremDoc sub_pos as "sub_pos"
/-- False の証明から任意の命題を導きます。 -/
TheoremDoc False.elim as "False.elim"
/-- 空集合は任意の集合の部分集合です。 -/
TheoremDoc Set.empty_subset as "Set.empty_subset"
/-- 両端を含まない開区間です。 -/
DefinitionDoc Set.Ioo as "Set.Ioo"

/-- 集合の外延性を一段だけ適用し、各元の所属条件の同値から集合の等号を導きます。 -/
TheoremDoc Set.ext as "Set.ext"
