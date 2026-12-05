# frozen_string_literal: true

module Shape
  R = Lydite::Runtime

  module_function

  def encode(value, shape)
    return value if shape == "nat"
    return value ? 1 : 0 if shape == "bool"
    return R.list_of(value.map { encode(_1, shape["list"]) }) if shape.key?("list")

    ctors = shape.fetch("ind")
    tag = ctors.index { |name, _| name == value.fetch("ctor") }
    fields = value.fetch("fields").zip(ctors[tag][1]).map { |v, s| encode(v, s) }
    fields.empty? ? tag : R::Ctor.new(tag, fields)
  end

  def decode(value, shape)
    return value if shape == "nat"
    return value == 1 if shape == "bool"
    return R.list_to_a(value).map { decode(_1, shape["list"]) } if shape.key?("list")

    name, field_shapes = shape.fetch("ind").fetch(R.tag(value))
    objs = value.is_a?(Integer) ? [] : value.objs
    {"ctor" => name, "fields" => objs.zip(field_shapes).map { |v, s| decode(v, s) }}
  end
end
