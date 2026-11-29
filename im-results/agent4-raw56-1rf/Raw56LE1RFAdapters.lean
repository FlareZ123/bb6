import Raw56LE23828
import Raw56LE23939
import Raw56LE23941
import Raw56LE24607

open BB6Coverage

namespace BB6.Agent4Raw56.LE23904
abbrev table := LEStutter.table .one false
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := LE24607.never false m h
end BB6.Agent4Raw56.LE23904

namespace BB6.Agent4Raw56.LE24607Adapter
abbrev table := LEStutter.table .one true
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := LE24607.never true m h
end BB6.Agent4Raw56.LE24607Adapter

namespace BB6.Agent4Raw56.LE23939Adapter
abbrev table := LEStutter.table .two false
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := LE23939.never false m h
end BB6.Agent4Raw56.LE23939Adapter

namespace BB6.Agent4Raw56.LE23940
abbrev table := LEStutter.table .two true
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := LE23939.never true m h
end BB6.Agent4Raw56.LE23940
