import Raw46OneRACounters
namespace BB6Generated.Raw46Hard1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent12Raw46.OneRACounters
-- 1RB---1RC0RE0RD1RA1LD0LC0RB1RF1LF0LD
abbrev p0 := pT false
theorem safe0 (m : Machine) (hm : compatible p0 m) : WeightedBound 120000 m := safeT false 120000 m hm
-- 1RB---1RC0RF0RD1RA1LD0LC1LE0LD0RB1RE
abbrev p1 := pT true
theorem safe1 (m : Machine) (hm : compatible p1 m) : WeightedBound 120000 m := safeT true 120000 m hm
-- 1RB---1RC0RE0RD1RA1LD0LC0RF0LD0RB0LD
abbrev p2 := pQ .zeroR false
theorem safe2 (m : Machine) (hm : compatible p2 m) : WeightedBound 120000 m := safeQ .zeroR false 120000 m hm
-- 1RB---1RC0RF0RD1RA1LD0LC0RB0LD0RE0LD
abbrev p3 := pQ .zeroR true
theorem safe3 (m : Machine) (hm : compatible p3 m) : WeightedBound 120000 m := safeQ .zeroR true 120000 m hm
-- 1RB---1RC0RE0RD1RA1LD0LC0RF1LE0RB0LD
abbrev p4 := pQ .zeroL false
theorem safe4 (m : Machine) (hm : compatible p4 m) : WeightedBound 120000 m := safeQ .zeroL false 120000 m hm
-- 1RB---1RC0RF0RD1RA1LD0LC0RB0LD0RE1LF
abbrev p5 := pQ .zeroL true
theorem safe5 (m : Machine) (hm : compatible p5 m) : WeightedBound 120000 m := safeQ .zeroL true 120000 m hm
-- 1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB0LD
abbrev p6 := pQ .oneL false
theorem safe6 (m : Machine) (hm : compatible p6 m) : WeightedBound 120000 m := safeQ .oneL false 120000 m hm
-- 1RB---1RC0RF0RD1RA1LD0LC0RB0LD1RE0LD
abbrev p7 := pQ .oneL true
theorem safe7 (m : Machine) (hm : compatible p7 m) : WeightedBound 120000 m := safeQ .oneL true 120000 m hm
-- 1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB1LB
abbrev p8 := pQ .oneB false
theorem safe8 (m : Machine) (hm : compatible p8 m) : WeightedBound 120000 m := safeQ .oneB false 120000 m hm
-- 1RB---1RC0RF0RD1RA1LD0LC0RB1LB1RE0LD
abbrev p9 := pQ .oneB true
theorem safe9 (m : Machine) (hm : compatible p9 m) : WeightedBound 120000 m := safeQ .oneB true 120000 m hm
-- 1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB1LF
abbrev p10 := pQ .oneF false
theorem safe10 (m : Machine) (hm : compatible p10 m) : WeightedBound 120000 m := safeQ .oneF false 120000 m hm
-- 1RB---1RC0RF0RD1RA1LD0LC0RB1LE1RE0LD
abbrev p11 := pQ .oneF true
theorem safe11 (m : Machine) (hm : compatible p11 m) : WeightedBound 120000 m := safeQ .oneF true 120000 m hm
end BB6Generated.Raw46Hard1RA
