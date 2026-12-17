import Game.Topics.Quantifiers
import Mathlib.Tactic.ApplyAt

/-- 任意の命題について古典的な決定可能性を局所的に利用できるようにします。証明目標を直接解く操作ではありません。 -/
TacticDoc «classical»
/-- `cases p` は Bool などの帰納型のコンストラクタに従って場合分けします。 -/
TacticDoc «cases»
/-- True の証明を表すコンストラクタです。 -/
TheoremDoc True.intro as "真の証明（True.intro）"
